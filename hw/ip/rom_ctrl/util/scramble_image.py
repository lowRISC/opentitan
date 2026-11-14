#!/usr/bin/env python3
# Copyright lowRISC contributors (OpenTitan project).
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0
'''Script for scrambling a ROM or SRAM image'''

import argparse
from dataclasses import dataclass
from enum import Enum
import sys
from typing import Dict, IO, Optional, Tuple

import hjson  # type: ignore
from Crypto.Hash import cSHAKE256

from mem import MemChunk, MemFile
from util.design.prince import prince, sbox  # type: ignore
from util.design.secded_gen import ecc_encode_many  # type: ignore


class ScramblingMode(Enum):
    ROM0 = "base-rom"
    ROM1 = "second-rom"
    SRAM = "sram"


_UDict = Dict[object, object]


@dataclass(frozen=True)
class ScramblerCfg:
    '''The scrambling configuration of a memory'''
    disable: bool
    nonce: int
    nonce_width: int
    key: int
    key_width: int
    base: int
    size_words: int
    num_rounds_half: int
    subst_perm_rounds: int


class MemoryController:
    PARAM_VALUE = "__value"

    def __init__(
            self, top_mem_ctrl: _UDict, secrets_mem_ctrl: _UDict, ctrl_name: str,
            memory_type: str, mode: str):
        '''A memory controller constructor
        @mem_ctrl The memory controller hjson dictionary (in the top configuration)
        @mem_ctrl The memory controller hjson dictionary (in the secrets file)
        @ctrl_name is the memory controller IP block name (e.g. 'rom_ctrl0' for the base ROM)
        @memory_type is the memory type this memory controller run ('rom' or 'ram')
        @mode is the memory scrambling mode
        '''

        memory_type, key_name, nonce_name = {
            ScramblingMode.ROM0.value: ["rom", "RndCnstScrKey", "RndCnstScrNonce"],
            ScramblingMode.ROM1.value: ["rom", "RndCnstScrKey", "RndCnstScrNonce"],
            ScramblingMode.SRAM.value: ["ram", "RndCnstSramKey", "RndCnstSramNonce"],
        }[mode]

        assert memory_type is not None
        assert key_name is not None
        assert nonce_name is not None

        size_words = MemoryController._get_size_words(secrets_mem_ctrl, memory_type)
        base = MemoryController._get_base(secrets_mem_ctrl, memory_type)
        # Merge parameters of the top configuration and secrets. The secrets take precedence
        params = MemoryController._get_params(top_mem_ctrl) | \
            MemoryController._get_params(secrets_mem_ctrl)
        nonce, nonce_width = MemoryController._get_param_cnst(params, nonce_name)
        scr_key, scr_key_width = MemoryController._get_param_cnst(params, key_name)
        if mode == ScramblingMode.SRAM.value:
            # prim_ram_1p_scr only uses the low `64 * NumParScr` bits of the nonce: 64 for the
            # 39-bit words of an sram_ctrl. Its address scrambling nonce is the top of those bits.
            nonce_width = 64
            nonce &= (1 << nonce_width) - 1
        # Only rom_ctrl offers this knob; an sram_ctrl always scrambles.
        scrambling_disabled = MemoryController._get_param_bit(
            params, "SecDisableScrambling", default=False)
        # The round counts are parameters of sram_ctrl. rom_ctrl does not expose them, so the
        # values prim_ram_1p_scr and prim_rom_adv default to are used there.
        num_rounds_half = MemoryController._get_param_int(
            params, "NumPrinceRoundsHalf", default=3)
        subst_perm_rounds = MemoryController._get_param_int(
            params, "NumAddrScrRounds", default=2)

        self.ctrl_name = ctrl_name
        self.memory_type = memory_type
        self.scrambler_cfg = ScramblerCfg(disable=scrambling_disabled,
                                          nonce=nonce, nonce_width=nonce_width,
                                          key=scr_key, key_width=scr_key_width,
                                          base=base, size_words=size_words,
                                          num_rounds_half=num_rounds_half,
                                          subst_perm_rounds=subst_perm_rounds)

    @staticmethod
    def _get_params(module: _UDict) -> Dict[str, _UDict]:
        params = module.get('param_list')
        assert isinstance(params, list)
        param_decl = module.get('param_decl', {})
        assert isinstance(param_decl, dict)

        named_params = {}  # type: Dict[str, _UDict]
        for param in params:
            name = param.get('name')
            assert isinstance(name, str)
            assert name not in named_params

            # If we find a correspond parameter declaration, we add it
            # to returned dictionary.
            if name in param_decl:
                param["param_decl"] = param_decl[name]
                value = param_decl[name]
            else:
                value = param.get('default')
            # Create a new field in the dictionary holding the value (ie param_decl
            # or default if not provided).
            assert MemoryController.PARAM_VALUE not in param
            param[MemoryController.PARAM_VALUE] = value
            named_params[name] = param

        return named_params

    @staticmethod
    def _get_param_cnst(params: Dict[str, _UDict], name: str) -> Tuple[int, int]:
        param = params.get(name)
        assert isinstance(param, dict)

        val = param.get(MemoryController.PARAM_VALUE)
        assert isinstance(val, str)
        val = int(val, 0)

        width = param.get("randwidth")
        assert isinstance(width, int)

        assert 0 <= val < (1 << width)

        return val, width

    @staticmethod
    def _get_param_int(params: Dict[str, _UDict], name: str, default: int) -> int:
        '''Get the value of the int parameter called name

        Return default if the memory controller has no such parameter. The
        value is an integer or a string that holds one, such as "2".

        '''
        param = params.get(name)
        if param is None:
            return default
        assert isinstance(param, dict)

        if param.get('type') != 'int':
            raise TypeError(f"parameter {name} has type {param.get('type')}, expected int")
        val = param.get(MemoryController.PARAM_VALUE)
        if isinstance(val, int):
            return val
        if isinstance(val, str):
            try:
                return int(val, 0)
            except ValueError:
                pass
        raise TypeError(f"parameter {name} has value {val!r}, expected an integer")

    @staticmethod
    def _get_param_bit(params: Dict[str, _UDict], name: str, default: bool) -> bool:
        '''Get the value of the bit parameter called name

        Return default if the memory controller has no such parameter. The
        value is a string with a 1-bit literal, such as "1'b0".

        '''
        param = params.get(name)
        if param is None:
            return default
        assert isinstance(param, dict)

        if param.get('type') != 'bit':
            raise TypeError(f"parameter {name} has type {param.get('type')}, expected bit")
        val = param.get(MemoryController.PARAM_VALUE)
        if not isinstance(val, str):
            raise TypeError(f"parameter {name} has value {val!r}, expected a string")
        assert 'b' in val, f"invalid bit value for parameter {name}"
        val_width, val = val.split("'b")
        assert int(val_width) == 1, f"parameter {name} has value unexpected width {val_width}"

        val = int(val, 0)
        assert 0 <= val <= 1, f"invalid bit value for parameter {name}"

        return bool(val)

    @staticmethod
    def _get_size_words(module: _UDict, memory_type: str) -> int:
        memory = module.get("memory")
        assert isinstance(memory, dict)
        memory = memory.get(memory_type)
        assert isinstance(memory, dict)
        size_words_bytes_str = memory.get("size")
        assert isinstance(size_words_bytes_str, str)
        size_words_bytes = int(size_words_bytes_str, 16)
        assert size_words_bytes % 4 == 0
        return size_words_bytes // 4

    @staticmethod
    def _get_base(module: _UDict, memory_type: str) -> int:
        base = module.get("base_addrs")
        assert isinstance(base, dict)
        base_addr_rom = base.get(memory_type)
        assert isinstance(base_addr_rom, dict)
        base_addr = base_addr_rom.get("hart")
        assert isinstance(base_addr, str)
        return int(base_addr, 16)

    @staticmethod
    def from_hjson_path(top_cfg_path: str, secrets_path: str, mode: str) \
            -> Optional["MemoryController"]:
        with open(secrets_path, "r", encoding='utf-8') as handle:
            secrets = hjson.load(handle, use_decimal=True)
        with open(top_cfg_path, "r", encoding='utf-8') as handle:
            top = hjson.load(handle, use_decimal=True)

        assert isinstance(secrets, dict)
        assert isinstance(top, dict)
        top_modules = top.get('module')
        secrets_modules = secrets.get('module')
        assert isinstance(top_modules, list)
        assert isinstance(secrets_modules, list)

        for entry in secrets_modules:
            assert isinstance(entry, dict)
            entry_type = entry.get('type')
            assert isinstance(entry_type, str)
            entry_name = entry.get('name')
            assert isinstance(entry_name, str)

            # Find the corresponding entry in the top cfg.
            found = False
            for top_entry in top_modules:
                assert isinstance(top_entry, dict)
                top_entry_type = top_entry.get('type')
                assert isinstance(top_entry_type, str)
                top_entry_name = top_entry.get('name')
                assert isinstance(top_entry_name, str)
                if top_entry_type == entry_type and top_entry_name == entry_name:
                    found = True
                    break
            assert found, "secrets file contain entry for module '{entry_name}'," + \
                " but it does not exist in the top configuration"

            if mode == ScramblingMode.ROM0.value:
                # Earlgrey has only one ROM, named `rom_ctrl`, while Darjeeling's
                # first ROM is named `rom_ctrl0`
                if entry_name in ("rom_ctrl", "rom_ctrl0"):
                    if entry_type == "rom_ctrl":
                        return MemoryController(top_entry, entry, entry_name, entry_type, mode)
            elif mode == ScramblingMode.ROM1.value:
                if entry_name == "rom_ctrl1" and entry_type == "rom_ctrl":
                    return MemoryController(top_entry, entry, entry_name, entry_type, mode)
            elif mode == ScramblingMode.SRAM.value:
                if entry_name == "sram_ctrl_main" and entry_type == "sram_ctrl":
                    return MemoryController(top_entry, entry, entry_name, entry_type, mode)

        return None


PRESENT_SBOX4 = [
    0xc, 0x5, 0x6, 0xb,
    0x9, 0x0, 0xa, 0xd,
    0x3, 0xe, 0xf, 0x8,
    0x4, 0x7, 0x1, 0x2
]

PRESENT_SBOX4_INV = [
    0x5, 0xe, 0xf, 0x8,
    0xc, 0x1, 0x2, 0xd,
    0xb, 0x4, 0x6, 0x3,
    0x0, 0x7, 0x9, 0xa
]


def subst_perm_enc(data: int, key: int, width: int, num_rounds: int) -> int:
    '''A model of prim_subst_perm in encrypt mode'''
    assert 0 <= width
    assert 0 <= data < (1 << width)
    assert 0 <= key < (1 << width)

    full_mask = (1 << width) - 1
    bfly_mask = (1 << (2 * (width // 2))) - 1

    for rnd in range(num_rounds):
        data_xor = data ^ key

        # SBox layer
        data_sbox = sbox(data_xor, width, PRESENT_SBOX4)

        # Reverse the vector
        data_rev = 0
        for i in range(width):
            bit = (data_sbox >> i) & 1
            data_rev |= bit << (width - 1 - i)

        # Butterfly
        data_bfly = data_rev & (full_mask & ~bfly_mask)
        for i in range(width // 2):
            # data_bfly[i] = data_rev[2i]
            bit = (data_rev >> (2 * i)) & 1
            data_bfly |= bit << i
            # data_bfly[width/2 + i] = data_rev[2i+1]
            bit = (data_rev >> (2 * i + 1)) & 1
            data_bfly |= bit << (width // 2 + i)

        data = data_bfly

    return data ^ key


def subst_perm_dec(data: int, key: int, width: int, num_rounds: int) -> int:
    '''A model of prim_subst_perm in decrypt mode'''
    assert 0 <= width
    assert 0 <= data < (1 << width)
    assert 0 <= key < (1 << width)

    full_mask = (1 << width) - 1
    bfly_mask = (1 << (2 * (width // 2))) - 1

    for rnd in range(num_rounds):
        data_xor = data ^ key

        # Butterfly
        data_bfly = data_xor & (full_mask & ~bfly_mask)
        for i in range(width // 2):
            # data_bfly[2i] = data_xor[i]
            bit = (data_xor >> i) & 1
            data_bfly |= bit << (2 * i)
            # data_bfly[2i+1] = data_xor[i + width // 2]
            bit = (data_xor >> (i + width // 2)) & 1
            data_bfly |= bit << (2 * i + 1)

        # Reverse the vector
        data_rev = 0
        for i in range(width):
            bit = (data_bfly >> i) & 1
            data_rev |= bit << (width - 1 - i)

        # Inverse SBox layer
        data = sbox(data_rev, width, PRESENT_SBOX4_INV)

    return data ^ key


class Scrambler:
    def __init__(self, cfg: ScramblerCfg, hash_file: Optional[IO[str]]):
        assert cfg.nonce_width > 0
        assert cfg.key_width > 0
        assert 0 <= cfg.nonce < (1 << cfg.nonce_width)
        assert 0 <= cfg.key < (1 << cfg.key_width)
        assert 0 < cfg.size_words < (1 << 64)

        self.cfg = cfg
        self.hash_file = hash_file

        self._addr_width = (cfg.size_words - 1).bit_length()

    def is_disabled(self) -> bool:
        return self.cfg.disable

    @staticmethod
    def from_hjson_path(top_cfg_path: str, secrets_path: str, mode: str,
                        hash_file: Optional[IO[str]]) -> 'Scrambler':
        mem_ctrl = MemoryController.from_hjson_path(top_cfg_path, secrets_path, mode)
        assert mem_ctrl is not None

        return Scrambler(mem_ctrl.scrambler_cfg, hash_file)

    def flatten(self, mem: MemFile) -> MemFile:
        '''Flatten and pad mem up to the correct size

        This adds 8 trailing zero words as space to store the expected hash.
        These are (obviously!) not the right hash: we inject them properly
        later.

        '''
        digest_size_words = 8
        initial_len = self.cfg.size_words - digest_size_words

        flattened = mem.flatten(initial_len)
        assert len(flattened.chunks) == 1
        assert len(flattened.chunks[0].words) == initial_len

        # Add the 8 trailing zero words. We do it here, rather than passing
        # size_words to mem.flatten, to make sure that we see the error if
        # mem is too big.
        flattened.chunks[0].words += [0] * digest_size_words

        return flattened

    def get_keystream(self, log_addr: int, width: int) -> int:
        assert (log_addr >> self._addr_width) == 0
        assert 0 < width <= 64

        data_nonce_width = 64 - self._addr_width
        data_scr_nonce = self.cfg.nonce & ((1 << data_nonce_width) - 1)
        to_scramble = (data_scr_nonce << self._addr_width) | log_addr
        full_keystream = int(
            prince(to_scramble, self.cfg.key, self.cfg.num_rounds_half))

        return full_keystream & ((1 << width) - 1)

    def addr_sp_enc(self, log_addr: int) -> int:
        assert self._addr_width < self.cfg.nonce_width
        data_nonce_width = self.cfg.nonce_width - self._addr_width
        addr_scr_nonce = self.cfg.nonce >> data_nonce_width
        if (self.cfg.size_words == 2**self._addr_width):
            # Because the memory depth is exactly the size addressable by _addr_width, we can
            # simply pass the full address through the S&P network.
            sp_width = self._addr_width
            num_chunks = 1
        else:
            # The memory depth is not a power of two. We split the memory into `num_chunks` chunks
            # with a power-of-two depth. Within the chunks, addresses get scrambled with the S&P
            # network. The distribution of the chunks onto the actual memory is determined by the
            # `off_addr` bits of the nonce.
            sp_depth = self.cfg.size_words & (-self.cfg.size_words)
            num_chunks = self.cfg.size_words // sp_depth
            assert num_chunks * sp_depth == self.cfg.size_words
            sp_width = (sp_depth - 1).bit_length()
        # Pass the `sp_width` LSBs through the S&P network.
        sp_addr = log_addr & ((1 << sp_width) - 1)
        sp_nonce = addr_scr_nonce & ((1 << sp_width) - 1)
        sp_encrypted_addr = subst_perm_enc(sp_addr, sp_nonce, sp_width,
                                           self.cfg.subst_perm_rounds)
        if (self.cfg.size_words == 2**self._addr_width):
            encrypted_addr = sp_encrypted_addr
        else:
            # Strip off the top-most `off_width` bits of the address and nonce to compute the chunk
            # offset.
            off_addr = log_addr >> sp_width
            off_nonce = addr_scr_nonce >> sp_width
            # Compute the offset and wrap around if necessary.
            off_encrypted = (off_addr + off_nonce) % num_chunks
            # Stitch the decrypted address together.
            encrypted_addr = (off_encrypted << sp_width) + sp_encrypted_addr
        return encrypted_addr

    def addr_sp_dec(self, phy_addr: int) -> int:
        assert self._addr_width < self.cfg.nonce_width
        data_nonce_width = self.cfg.nonce_width - self._addr_width
        addr_scr_nonce = self.cfg.nonce >> data_nonce_width
        if (self.cfg.size_words == 2**self._addr_width):
            # Because the memory depth is exactly the size addressable by _addr_width, we can
            # simply pass the full address through the S&P network.
            sp_width = self._addr_width
            num_chunks = 1
        else:
            # The memory depth is not a power of two. We split the memory into `num_chunks` chunks
            # with a power-of-two depth. Within the chunks, addresses get scrambled with the S&P
            # network. The distribution of the chunks onto the actual memory is determined by the
            # `off_addr` bits of the nonce.
            sp_depth = self.cfg.size_words & (-self.cfg.size_words)
            num_chunks = self.cfg.size_words // sp_depth
            assert num_chunks * sp_depth == self.cfg.size_words
            sp_width = (sp_depth - 1).bit_length()
        # Pass the `sp_width` LSBs through the S&P network.
        sp_addr = phy_addr & ((1 << sp_width) - 1)
        sp_nonce = addr_scr_nonce & ((1 << sp_width) - 1)
        sp_decrypted_addr = subst_perm_dec(sp_addr, sp_nonce, sp_width,
                                           self.cfg.subst_perm_rounds)
        if (self.cfg.size_words == 2**self._addr_width):
            decrypted_addr = sp_decrypted_addr
        else:
            # Strip off the top-most `off_width` bits of the address and nonce to compute the chunk
            # offset.
            off_addr = phy_addr >> sp_width
            off_nonce = addr_scr_nonce >> sp_width
            # Compute the offset and wrap around if necessary. This must be the inverse of the
            # addition performed in addr_sp_enc, i.e. subtraction, so that addr_sp_dec is the
            # true inverse of addr_sp_enc for every nonce value.
            off_decrypted = (off_addr - off_nonce) % num_chunks
            # Stitch the decrypted address together.
            decrypted_addr = (off_decrypted << sp_width) + sp_decrypted_addr
        return decrypted_addr

    def scramble_word(self, width: int, log_addr: int, clr_data: int) -> int:
        '''Scramble clr_data at the given logical address.'''
        keystream = self.get_keystream(log_addr, width)
        return keystream ^ clr_data

    def unscramble_word(self, width: int, log_addr: int, scr_data: int) -> int:
        keystream = self.get_keystream(log_addr, width)
        return keystream ^ scr_data

    def scramble(self, mem: MemFile) -> MemFile:
        assert len(mem.chunks) == 1
        assert len(mem.chunks[0].words) == self.cfg.size_words

        width = mem.width

        # Write addr_sp, data_sp for the S&P networks for address and data,
        # respectively. Write clr[i] for unscrambled data word i and scr[i] for
        # scrambled data word i. We need to construct scr[0], scr[1], ...,
        # scr[self.cfg.size_words].
        #
        # Then, for all i, we have:
        #
        #   clr[i] = PRINCE(i) ^ scr[addr_sp_enc(i)]
        #
        # Change coordinates by evaluating at addr_sp_dec(i):
        #
        #   clr[addr_sp_dec(i)] = PRINCE(addr_sp_dec(i)) ^ scr[i]
        #
        # so
        #
        #   scr[i] = clr[addr_sp_dec(i)] ^ PRINCE(addr_sp_dec(i))
        #
        # Using the scramble_word helper function, this is:
        #
        #   scr[i] = scramble_word(width, addr_sp_dec(i), clr[addr_sp_dec(i)])

        assert width <= 64

        scrambled = []
        for phy_addr in range(self.cfg.size_words):
            log_addr = self.addr_sp_dec(phy_addr)
            assert 0 <= log_addr < self.cfg.size_words

            clr_data = mem.chunks[0].words[log_addr]
            assert 0 <= clr_data < (1 << width)

            scrambled.append(self.scramble_word(width, log_addr, clr_data))

        return MemFile(mem.width, [MemChunk(0, scrambled)])

    def add_hash(self, scr_mem: MemFile) -> None:
        '''Calculate and insert a cSHAKE256 hash for scr_mem

        This reads all the scrambled data in logical order, except for the last
        8 words. It then calculates the resulting cSHAKE hash and finally
        inserts that hash (unscrambled) in as the top 8 words.

        '''
        # We only support flat memories of the correct length
        assert len(scr_mem.chunks) == 1
        assert scr_mem.chunks[0].base_addr == 0
        assert len(scr_mem.chunks[0].words) == self.cfg.size_words
        assert scr_mem.width == 39

        scr_chunk = scr_mem.chunks[0]

        bytes_per_word = 32 // 8
        num_digest_words = 256 // 32

        # Read out the scrambled data in logical address order
        to_hash = b''
        for log_addr in range(self.cfg.size_words - num_digest_words):
            phy_addr = self.addr_sp_enc(log_addr)
            scr_word = scr_chunk.words[phy_addr]
            # Note that a scrambled word with ECC amounts to 39bit. The
            # expression (39 + 7) // 8 calculates the amount of bytes that are
            # required to store these bits.
            to_hash += scr_word.to_bytes((39 + 7) // 8, byteorder='little')

        # Hash it
        hash_obj = cSHAKE256.new(data=to_hash,
                                 custom='ROM_CTRL'.encode('UTF-8'))
        digest_bytes = hash_obj.read(bytes_per_word * num_digest_words)
        digest256 = int.from_bytes(digest_bytes, byteorder='little')

        # Chop the 256-bit digest into 32-bit words. These words should never
        # be read "unscrambled": the rom_ctrl checker reads them raw. We can
        # guarantee this by fiddling around with the top 7 bits (which are
        # otherwise ignored) to ensure that they unscramble to words with
        # invalid ECC checksums.
        mask32 = (1 << 32) - 1
        first_digest_idx = self.cfg.size_words - num_digest_words
        # Create a file to store the ROM hash.
        print('#include <stdint.h>\n', file = self.hash_file)
        print(f'const uint32_t kRomImageHash[{num_digest_words}] = {{', file = self.hash_file)
        for digest_idx in range(num_digest_words):
            log_addr = first_digest_idx + digest_idx
            w32 = (digest256 >> (32 * digest_idx)) & mask32
            found_mismatch = False

            for chk_bits in range(128):
                w39 = w32 | (chk_bits << 32)
                clr39 = self.unscramble_word(39, log_addr, w39)
                clr32 = clr39 & mask32
                exp39 = ecc_encode_many('inv_hsiao', 32, [clr32])[0][0]
                if clr39 != exp39:
                    # The checksum doesn't match. Excellent!
                    found_mismatch = True
                    break

            # Surely at least one of the 128 possible choices of top bits
            # should have given us an invalid checksum.
            assert found_mismatch

            phy_addr = self.addr_sp_enc(log_addr)
            scr_chunk.words[phy_addr] = w39
            print(f'  {w32:#08x},', file = self.hash_file)
        print('};', file = self.hash_file)


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument('top_hjson')
    parser.add_argument('secrets_hjson')
    parser.add_argument('mode')
    parser.add_argument('infile', type=argparse.FileType('rb'))
    parser.add_argument('outfile', type=argparse.FileType('w'))
    # A ROM's expected hash. An SRAM has none, so the argument is optional.
    parser.add_argument('hashfile', nargs='?', type=argparse.FileType('w'))

    args = parser.parse_args()
    is_rom = args.mode != ScramblingMode.SRAM.value
    if is_rom and args.hashfile is None:
        parser.error('a hash file is required when scrambling a ROM')

    scrambler = Scrambler.from_hjson_path(args.top_hjson, args.secrets_hjson,
                                          args.mode, args.hashfile)

    # Load the input ELF file
    clr_mem = MemFile.load_elf32(args.infile, scrambler.cfg.base)

    if is_rom:
        # Flatten the file, padding with pseudo-random data and ensuring it's
        # exactly scrambler.cfg.size_words words long.
        clr_flat = scrambler.flatten(clr_mem)
    else:
        # An SRAM image occupies part of the memory rather than all of it, but the address
        # scrambling spreads it over the whole array, so the untouched words have to be emitted
        # too: zero, with the integrity bits and scrambling the hardware expects on a read.
        clr_flat = clr_mem.flatten(scrambler.cfg.size_words)

    # If scrambling is disabled then the memory width is 32 bits, ie no ECC
    # and the data is not scrambled. There is also no hash added.
    if scrambler.is_disabled():
        print("scrambling disabled")
        clr_flat.write_vmem(args.outfile)
        return 0

    # Extend from 32 bits to 39 by adding Hsiao (39,32) ECC bits. ROM is not
    # yet scrambled, so we expect repeated words (padding, zeroes).
    clr_flat.add_ecc32(expect_repeats=True)
    assert clr_flat.width == 39

    # Scramble the memory
    scr_mem = scrambler.scramble(clr_flat)

    if not is_rom:
        scr_mem.write_vmem(args.outfile)
        return 0

    # Insert the expected hash here to the top 8 words
    scrambler.add_hash(scr_mem)

    # Check for collisions
    collisions = scr_mem.collisions()
    if collisions:
        print(
            'ERROR: This combination of ROM contents and scrambling\n'
            '       key results in one or more collisions where\n'
            '       different addresses have the same data.\n'
            '\n'
            '       Looks like we\'ve been (very) unlucky with the\n'
            '       birthday problem. As a work-around, try again after\n'
            '       generating some different RndCnst* parameters.\n',
            file=sys.stderr)
        print('{} colliding addresses:'.format(len(collisions)),
              file=sys.stderr)
        for addr0, addr1 in collisions:
            print('  {:#010x}, {:#010x}'.format(addr0, addr1), file=sys.stderr)
        return 1

    scr_mem.write_vmem(args.outfile)
    return 0


if __name__ == '__main__':
    sys.exit(main())
