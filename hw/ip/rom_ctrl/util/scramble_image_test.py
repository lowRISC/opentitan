# Copyright lowRISC contributors (OpenTitan project).
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0
'''Tests for the ROM image scrambler.'''

import io
import re
import unittest
from typing import List, Tuple

from mem import MemChunk, MemFile
from scramble_image import Scrambler, ScramblerCfg

from util.design.secded_gen import ecc_encode_many  # type: ignore

_ROM_WORDS = 16
_DIGEST_WORDS = 8
_MASK32 = (1 << 32) - 1


def _add_hash(fill_word: int) -> Tuple[Scrambler, List[int], List[int]]:
    '''Run add_hash on a small ROM where every word is fill_word

    Returns the scrambler, the physical ROM words and the hash file's words.
    '''
    hash_file = io.StringIO()
    cfg = ScramblerCfg(disable=False,
                       nonce=0x0123456789abcdef,
                       nonce_width=64,
                       key=0x00112233445566778899aabbccddeeff,
                       key_width=128,
                       base=0,
                       size_words=_ROM_WORDS,
                       num_rounds_half=3,
                       subst_perm_rounds=2)
    scrambler = Scrambler(cfg, hash_file)
    mem = MemFile(39, [MemChunk(0, [fill_word] * _ROM_WORDS)])
    scrambler.add_hash(mem)
    hash_words = [
        int(w, 16) for w in re.findall(r'0x[0-9a-f]+', hash_file.getvalue())
    ]
    return (scrambler, mem.chunks[0].words, hash_words)


class TestAddHash(unittest.TestCase):

    def test_digest_words_have_invalid_ecc(self) -> None:
        '''The digest words must unscramble to words with invalid ECC

        The ECC bits of a digest word are only non-zero if zero bits would
        unscramble to a valid word. That happens for 1 in 128 digest words, so
        use enough images to see it a few times.
        '''
        nonzero_ecc_bits = 0
        for fill_word in range(100):
            scrambler, words, hash_words = _add_hash(fill_word)
            self.assertEqual(len(hash_words), _DIGEST_WORDS)

            for idx, hash_word in enumerate(hash_words):
                log_addr = _ROM_WORDS - _DIGEST_WORDS + idx
                scr_word = words[scrambler.addr_sp_enc(log_addr)]
                msg = (f'fill_word={fill_word} idx={idx} '
                       f'scr_word={scr_word:#012x}')

                # The low 32 bits are the digest, which isn't scrambled.
                self.assertEqual(scr_word & _MASK32, hash_word, msg=msg)

                clr_word = scrambler.unscramble_word(39, log_addr, scr_word)
                valid_word = ecc_encode_many('inv_hsiao', 32,
                                             [clr_word & _MASK32])[0][0]
                self.assertNotEqual(clr_word, valid_word, msg=msg)

                # Zero check bits are only replaced if they give valid ECC,
                # and then flipping one bit is enough.
                zero_word = scrambler.unscramble_word(39, log_addr, hash_word)
                zero_is_valid = zero_word == ecc_encode_many(
                    'inv_hsiao', 32, [zero_word & _MASK32])[0][0]
                self.assertEqual(scr_word >> 32, int(zero_is_valid), msg=msg)

                nonzero_ecc_bits += (scr_word >> 32) != 0

        # Check that the images above cover the case in the docstring.
        self.assertGreater(nonzero_ecc_bits, 0)


if __name__ == '__main__':
    unittest.main()
