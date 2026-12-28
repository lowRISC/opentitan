#!/usr/bin/env python3
# Copyright lowRISC contributors (OpenTitan project).
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0
r"""OTP memory map class, used to create the associated RTL and
documentation, and to create OTP memory images for preloading.
"""
import logging as log
from math import ceil, log2
from pathlib import Path
from typing import Dict, List

from basegen.typing import ConfigT
from design.mubi.prim_mubi import is_width_valid, mubi_value_as_int
import hjson
from tabulate import tabulate
from topgen.secure_prng import SecurePrngFactory

from design.lib.common import check_bool, check_int, random_or_hexvalue

DIGEST_SUFFIX = "_DIGEST"
DIGEST_SIZE = 8

ZER_SUFFIX = "_ZER"
ZER_SIZE = 8

# This must match the rtl parameter ScrmblBlockWidth / 8
SCRAMBLE_BLOCK_WIDTH = 8


def _validate_otp(otp: Dict):
    '''Validate OTP entry'''
    otp.setdefault("depth", "1024")
    otp.setdefault("width", "2")
    otp["depth"] = check_int(otp["depth"])
    otp["width"] = check_int(otp["width"])
    otp["size"] = otp["depth"] * otp["width"]
    otp["addr_width"] = ceil(log2(check_int(otp["depth"])))
    otp["byte_addr_width"] = ceil(log2(otp["size"]))
    # Alignment of the partition offsets in bytes. By default, partitions are only aligned to the
    # scrambling block size.
    otp.setdefault("part_align", str(SCRAMBLE_BLOCK_WIDTH))
    otp["part_align"] = check_int(otp["part_align"])
    if otp["part_align"] <= 0 or otp["part_align"] % SCRAMBLE_BLOCK_WIDTH:
        raise RuntimeError("part_align must be a multiple of "
                           f"{SCRAMBLE_BLOCK_WIDTH} bytes")


def _validate_scrambling(scr: Dict, generate_fresh_keys: bool):
    '''Validate SCrambling entry'''
    scr.setdefault("key_size", "16")
    scr.setdefault("iv_size", "8")
    scr.setdefault("cnst_size", "16")
    scr["key_size"] = check_int(scr["key_size"])
    scr["iv_size"] = check_int(scr["iv_size"])
    scr["cnst_size"] = check_int(scr["cnst_size"])

    if "keys" not in scr:
        raise RuntimeError("Missing key configuration.")
    if "digests" not in scr:
        raise RuntimeError("Missing digest configuration.")

    for key in scr["keys"]:
        key.setdefault("name", "unknown_key_name")
        key.setdefault("value", "<random>")
        if generate_fresh_keys:
            prng = SecurePrngFactory.get("topgen")
            random_or_hexvalue(prng, key, "value", scr["key_size"] * 8)

    for dig in scr["digests"]:
        dig.setdefault("name", "unknown_key_name")
        dig.setdefault("iv_value", "<random>")
        dig.setdefault("cnst_value", "<random>")
        if generate_fresh_keys:
            random_or_hexvalue(prng, dig, "iv_value", scr["iv_size"] * 8)
            random_or_hexvalue(prng, dig, "cnst_value", scr["cnst_size"] * 8)

    scr["num_keys"] = len(scr["keys"])
    scr["num_digests"] = len(scr["digests"])


# round the offset up to the next multiple of the alignment
def _align(offset: int, align: int) -> int:
    return ceil(offset / align) * align


# if remaining number of bytes are not perfectly aligned, truncate
def _avail_blocks(size: int, align: int) -> int:
    return size // align


# distribute number of blocks among partitions
def _dist_blocks(num_blocks: int, parts: List, align: int):
    num_parts = len(parts)

    if not num_parts:
        return

    # Very slow looping
    for i in range(num_blocks):
        parts[i % num_parts]['size'] += align


# distribute unused otp bits
def _dist_unused(parts: List, unused: int, align: int):

    # determine how many aligned blocks are left
    # unaligned bits are not used
    leftover_blocks = _avail_blocks(unused, align)

    # sponge partitions are partitions that will accept leftover allocation
    sponge_parts = [part for part in parts if part['absorb']]

    # spread out the blocks
    _dist_blocks(leftover_blocks, sponge_parts, align)


# return aligned partition size
def _calc_size(part: Dict, size: int) -> int:

    size = SCRAMBLE_BLOCK_WIDTH * \
        int((size + SCRAMBLE_BLOCK_WIDTH - 1) / SCRAMBLE_BLOCK_WIDTH)

    if part["sw_digest"] or part["hw_digest"]:
        size += DIGEST_SIZE

    if part["zeroizable"]:
        size += ZER_SIZE

    return size


def _validate_part(part: Dict, key_names: List[str], is_last: bool, generate_fresh_keys: bool):
    '''Validates a partition within the OTP memory map'''
    part.setdefault("name", "unknown_name")
    part.setdefault("variant", "Unbuffered")
    part.setdefault("secret", False)
    part.setdefault("sw_digest", False)
    part.setdefault("hw_digest", False)
    part.setdefault("write_lock", "none")
    part.setdefault("read_lock", "none")
    part.setdefault("key_sel", "NoKey")
    part.setdefault("absorb", False)
    part.setdefault("iskeymgr_creator", False)
    part.setdefault("iskeymgr_owner", False)
    part.setdefault("zeroizable", False)
    part.setdefault("ignore_read_lock_in_rma", False)
    log.info("Validating partition {}".format(part["name"]))

    # Make sure these are boolean types (simplifies the mako templates)
    part["secret"] = check_bool(part["secret"])
    part["sw_digest"] = check_bool(part["sw_digest"])
    part["hw_digest"] = check_bool(part["hw_digest"])
    part["bkout_type"] = check_bool(part["bkout_type"])
    part["integrity"] = check_bool(part["integrity"])
    part["zeroizable"] = check_bool(part["zeroizable"])
    part["ignore_read_lock_in_rma"] = check_bool(part["ignore_read_lock_in_rma"])

    # basic checks
    if part["variant"] not in ["Unbuffered", "Buffered", "LifeCycle"]:
        raise RuntimeError("Invalid partition type {}".format(part["variant"]))

    # the DV and HW assumes that the last partition is always the life cycle
    # partition.
    if (part["variant"] == "LifeCycle") != is_last:
        raise RuntimeError("The last partition must always be the life cycle"
                           "partition")

    if part["key_sel"] not in (["NoKey"] + key_names):
        raise RuntimeError("Invalid key sel {}".format(part["key_sel"]))

    if check_bool(part["secret"]) and part["key_sel"] == "NoKey":
        raise RuntimeError(
            "A secret partition needs a key select value other than NoKey")

    if part["write_lock"].lower() not in ["digest", "csr", "none"]:
        raise RuntimeError("Invalid value for write_lock")

    if part["read_lock"].lower() not in ["digest", "csr", "none"]:
        raise RuntimeError("Invalid value for read_lock")

    if part["sw_digest"] and part["hw_digest"]:
        raise RuntimeError(
            "Partition cannot support both a SW and a HW digest at the same time."
        )

    if part["variant"] == "Unbuffered" and part["hw_digest"]:
        raise RuntimeError(
            "Unbuffered partitions with a HW digest are not supported at the moment."
        )

    if part["variant"] == "Buffered" and part["read_lock"].lower() == "csr":
        raise RuntimeError(
            "CSR read lock is only supported for SW partitions.")

    if not part["sw_digest"] and not part["hw_digest"]:
        if part["write_lock"].lower() == "digest" or part["read_lock"].lower(
        ) == "digest":
            raise RuntimeError(
                "A partition can only be write/read lockable if it has a hw or sw digest."
            )

    if not isinstance(part['items'], list):
        raise RuntimeError('the "items" key must contain a list')

    if len(part["items"]) == 0:
        log.warning("Partition does not contain any items.")

    # validate items and calculate partition size if necessary
    size = 0
    for item in part["items"]:
        _validate_item(item, part["variant"] == "Buffered", part["secret"], generate_fresh_keys)
        # if any item has key material, we need mark the partition as such
        if item["iskeymgr_creator"]:
            part["iskeymgr_creator"] = True
        elif item["iskeymgr_owner"]:
            part["iskeymgr_owner"] = True

        size += item["size"]

    # Partitions can either hold keymaterial for the creator stage or owner
    # stage, but not both. This is because the two have separate SW write
    # enable signals in HW.
    if part["iskeymgr_creator"] and part["iskeymgr_owner"]:
        raise RuntimeError(
            "Partition {} with key material for the key manager cannot be "
            "associated with the creator AND the owner.".format(part["name"]))

    # set size if not previously defined, otherwise check it against the
    # calculated size
    calc_size = _calc_size(part, size)
    if "size" not in part:
        part["size"] = calc_size
    elif int(part["size"]) < calc_size:
        raise RuntimeError(
            f"{part['name']} declared partition size {part['size']}B can't "
            f"fit all items, needs at least {calc_size}B")
    elif int(part["size"]) > calc_size:
        log.warning(
            f"{part['name']} declared partition size {part['size']}B exceeds "
            f"minimum required size {calc_size}B")
        log.warning(
            "Suggestion: avoid declaring the size since it will be computed")

    # Make sure this has integer type.
    part["size"] = check_int(part["size"])

    # Make sure partition size is aligned.
    if part["size"] % SCRAMBLE_BLOCK_WIDTH:
        raise RuntimeError(
            f"Partition size must be {SCRAMBLE_BLOCK_WIDTH * 8}-bit aligned")


def _validate_item(item: Dict, buffered: bool, secret: bool, generate_fresh_keys: bool):
    '''Validates an item within a partition'''
    item.setdefault("name", "unknown_name")
    item.setdefault("size", "0")
    item.setdefault("isdigest", "false")
    item.setdefault("iszer", "false")
    item.setdefault("ismubi", "false")
    item.setdefault("iskeymgr_creator", "false")
    item.setdefault("iskeymgr_owner", "false")

    # make sure these have the correct types
    item["iskeymgr_creator"] = check_bool(item["iskeymgr_creator"])
    item["iskeymgr_owner"] = check_bool(item["iskeymgr_owner"])
    item["isdigest"] = check_bool(item["isdigest"])
    item["iszer"] = check_bool(item["iszer"])
    item["ismubi"] = check_bool(item["ismubi"])
    item["size"] = check_int(item["size"])
    item_width = item["size"] * 8

    # Key material can either be for the creator stage or owner stage, but not
    # both. This is because the two have separate SW write enable signals in HW.
    if item["iskeymgr_creator"] and item["iskeymgr_owner"]:
        raise RuntimeError(
            "Key material for {} for sideloading into the key manager cannot be "
            "associated with the creator AND the owner.".format(item["name"]))

    # Key material for the keymgr needs to live in a buffered partition so that
    # it can be sideloaded. The partition should also be secret for
    # confidentiality.
    if item["iskeymgr_creator"] or item["iskeymgr_owner"]:
        if not buffered:
            raise RuntimeError(
                "Key material {} for sideloading into the key manager needs "
                "to be stored in a buffered partition.".format(item["name"]))
        if not secret:
            raise RuntimeError(
                "Key material {} for sideloading into the key manager needs "
                "to be stored in a secret partition.".format(item["name"]))

    # defaults are handled differently in case of mubi
    if item["ismubi"]:
        if not is_width_valid(item_width):
            raise RuntimeError("Mubi value {} has invalid width".format(
                item["name"]))
        # Convert default to correct mubi value
        item.setdefault("inv_default", "false")
        item["inv_default"] = check_bool(item["inv_default"])
        item["inv_default"] = mubi_value_as_int(item["inv_default"],
                                                item_width)
    else:
        # Generate random constant to be used when partition has
        # not been initialized yet or when it is in error state.
        if generate_fresh_keys:
            prng = SecurePrngFactory.get("topgen")
            random_or_hexvalue(prng, item, "inv_default", item_width)


# Return the offset of a partition that follows a partition ending at prev_end.
def _part_offset(part: Dict, prev_end: int, align: int) -> int:
    if "offset" not in part:
        return _align(prev_end, align)

    # check_int returns a boolean unchanged, which must not end up in the generated files.
    offset = int(check_int(part["offset"]))
    if offset % align:
        raise RuntimeError(f"Offset {offset} of partition {part['name']} is "
                           f"not a multiple of {align} bytes")
    if offset < prev_end:
        raise RuntimeError(f"Partition {part['name']} cannot start at offset {offset} "
                           f"because the previous partition ends at offset {prev_end}")
    return offset


def _validate_mmap(config: Dict, generate_fresh_keys: bool) -> Dict:
    '''Validate the memory map configuration'''

    # Get valid key names.
    key_names = []
    for key in config["scrambling"]["keys"]:
        key_names.append(key["name"])

    if not isinstance(config['partitions'], list):
        raise RuntimeError('the "partitions" key must contain a list')

    # validate inputs before use
    allocated = 0
    first = 0
    align = config['otp']['part_align']
    for k, part in enumerate(config["partitions"]):
        _validate_part(part, key_names, k == (len(config["partitions"]) - 1), generate_fresh_keys)
        # The generated constants and testbench do not support a gap before the first partition.
        if k == 0 and check_int(part.get("offset", 0)) != 0:
            raise RuntimeError("The first partition must start at offset 0")
        offset = _part_offset(part, allocated, align)
        # Absorbing partitions grow up to the next explicit offset.
        if "offset" in part:
            _dist_unused(config["partitions"][first:k], offset - allocated, align)
            first = k
        allocated = offset + part['size']

    # distribute unallocated bits
    _dist_unused(config["partitions"][first:], config['otp']['size'] - allocated, align)

    # Determine offsets and generation dicts
    offset = 0
    part_dict = {}
    for j, part in enumerate(config["partitions"]):

        if part['name'] in part_dict:
            raise RuntimeError('Partition name {} is not unique'.format(
                part['name']))

        # This can leave a gap after the previous partition. Gaps do not belong to any partition.
        offset = _part_offset(part, offset, align)
        part['offset'] = offset

        log.info("Partition {} at offset {} size {}".format(
            part["name"], part["offset"], part["size"]))

        # Loop over items within a partition
        item_dict = {}
        for k, item in enumerate(part["items"]):
            if item['name'] in item_dict:
                raise RuntimeError('Item name {} is not unique'.format(
                    item['name']))
            item['offset'] = offset
            log.info("> Item {} at offset {} with size {}".format(
                item["name"], offset, item["size"]))
            offset += check_int(item["size"])
            item_dict[item['name']] = k

        # Place digest at the end of a partition unless it is zeroizable
        if part["sw_digest"] or part["hw_digest"]:
            digest_name = part["name"] + DIGEST_SUFFIX
            zer_size = ZER_SIZE if part["zeroizable"] else 0
            if digest_name in item_dict:
                raise RuntimeError(
                    'Digest name {} is not unique'.format(digest_name))
            item_dict[digest_name] = len(part["items"])
            part["items"].append({
                "name":
                digest_name,
                "size":
                DIGEST_SIZE,
                "offset":
                check_int(part["offset"]) + check_int(part["size"]) -
                DIGEST_SIZE - zer_size,
                "ismubi":
                False,
                "isdigest":
                True,
                "iszer":
                False,
                "inv_default":
                "<random>",
                "iskeymgr_creator":
                False,
                "iskeymgr_owner":
                False
            })
            # Randomize the digest default.
            if generate_fresh_keys:
                prng = SecurePrngFactory.get("topgen")
                random_or_hexvalue(prng, part["items"][-1], "inv_default",
                                   DIGEST_SIZE * 8)

            # We always place the digest into the last 64bit word
            # of a partition.
            canonical_offset = (check_int(part["offset"]) +
                                check_int(part["size"]) -
                                DIGEST_SIZE - zer_size)
            if offset > canonical_offset:
                raise RuntimeError(
                    "Not enough space in partition "
                    "{} to accommodate a digest. Bytes available "
                    "= {}, bytes allocated to items = {}".format(
                        part["name"], part["size"], offset - part["offset"]))

            offset = canonical_offset
            log.info("> Adding digest {} at offset {} with size {}".format(
                digest_name, offset, DIGEST_SIZE))
            offset += DIGEST_SIZE

        # Place zeroization field after the digest.
        if part["zeroizable"]:
            zer_name = part["name"] + ZER_SUFFIX
            if zer_name in item_dict:
                raise RuntimeError(
                    'Digest name {} is not unique'.format(zer_name))
            item_dict[zer_name] = len(part["items"])
            part["items"].append({
                "name":
                zer_name,
                "size":
                ZER_SIZE,
                "offset":
                check_int(part["offset"]) + check_int(part["size"]) -
                ZER_SIZE,
                "ismubi":
                False,
                "isdigest":
                False,
                "iszer":
                True,
                "inv_default":
                0,
                "iskeymgr_creator":
                False,
                "iskeymgr_owner":
                False
            })

            # We always place the zeroization field into a 64-bit word after the data.
            canonical_offset = (check_int(part["offset"]) +
                                check_int(part["size"]) - ZER_SIZE)
            if offset > canonical_offset:
                raise RuntimeError(
                    "Not enough space in partition "
                    "{} to accommodate a zeroization field. Bytes available "
                    "= {}, bytes allocated to items = {}".format(
                        part["name"], part["size"], offset - part["offset"]))

            offset = canonical_offset
            log.info("> Adding digest {} at offset {} with size {}".format(
                zer_name, offset, ZER_SIZE))
            offset += ZER_SIZE

        # check offsets and size
        if offset > check_int(part["offset"]) + check_int(part["size"]):
            raise RuntimeError("Not enough space in partition "
                               "{} to accommodate all items. Bytes available "
                               "= {}, bytes allocated to items = {}".format(
                                   part["name"], part["size"],
                                   offset - part["offset"]))

        offset = check_int(part["offset"]) + check_int(part["size"])

        part_dict.setdefault(part['name'], {'index': j, 'items': item_dict})

    if offset > config["otp"]["size"]:
        raise RuntimeError(
            "OTP is not big enough to store all partitions. "
            "Bytes available {}, bytes required {}", config["otp"]["size"],
            offset)

    log.info("Total number of partitions: {}".format(len(
        config["partitions"])))
    log.info("Bytes available in OTP: {}".format(config["otp"]["size"]))
    log.info("Bytes required for partitions: {}".format(offset))

    # return the partition/item index dict
    return part_dict


class OtpMemMap():

    # This holds the config dict.
    config = {}
    # This holds the partition/item index dict for fast access.
    part_dict = {}

    def __init__(self, config, generate_fresh_keys: bool = False):

        log.info('')
        log.info('Parse and translate OTP memory map.')
        log.info('')

        if "otp" not in config:
            raise RuntimeError("Missing otp configuration.")
        if "scrambling" not in config:
            raise RuntimeError("Missing scrambling configuration.")
        if "partitions" not in config:
            raise RuntimeError("Missing partition configuration.")

        # Validate OTP info.
        _validate_otp(config["otp"])
        # Validate scrambling info.
        _validate_scrambling(config["scrambling"], generate_fresh_keys)
        # Validate memory map.
        self.part_dict = _validate_mmap(config, generate_fresh_keys)

        self.config = config

        log.info('')
        log.info('Successfully parsed and translated OTP memory map.')
        log.info('')

    @classmethod
    def from_mmap_path(cls, mmap_path: Path, generate_fresh_keys: bool = False) -> 'OtpMemMap':
        try:
            with open(mmap_path, 'r') as infile:
                config = hjson.load(infile)
        except OSError as e:
            log.error(f"Failed to open file: {e}")
            exit(1)
        except Exception as e:
            log.error(f"Some error loading {mmap_path} into hjson: {e}")
            exit(1)

        try:
            otp_mmap = cls(config, generate_fresh_keys)
        except RuntimeError as err:
            log.error(err)
            exit(1)
        return otp_mmap

    @classmethod
    def create_partitions_table(cls, partitions: ConfigT) -> str:
        header = [
            "Partition", "Secret", "Buffered", "Zeroizable",
            "Integrity", "WR Lockable", "RD Lockable", "Description"
        ]
        table = [header]
        colalign = ("center", ) * len(header[:-1]) + ("left", )
        for part in partitions:
            is_secret = "yes" if check_bool(part["secret"]) else "no"
            is_buffered = "yes" if part["variant"] in [
                "Buffered", "LifeCycle"
            ] else "no"
            is_zeroizable = "yes" if check_bool(part["zeroizable"]) else "no"
            wr_lockable = "no"
            if part["write_lock"].lower() in ["csr", "digest"]:
                wr_lockable = "yes (" + part["write_lock"] + ")"
            rd_lockable = "no"
            if part["read_lock"].lower() in ["csr", "digest"]:
                rd_lockable = "yes (" + part["read_lock"] + ")"
            integrity = "no"
            if part["integrity"]:
                integrity = "yes"
            desc = " ".join(part.get("desc", "").split("\n"))
            row = [
                part["name"], is_secret, is_buffered, is_zeroizable, integrity,
                wr_lockable, rd_lockable, desc
            ]
            table.append(row)

        return tabulate(table,
                        headers="firstrow",
                        tablefmt="pipe",
                        colalign=colalign)

    @classmethod
    def create_mmap_table(cls, partitions: ConfigT) -> str:
        header = [
            "Index", "Partition", "Size [B]", "Zeroizable",
            "Access Granule", "Item", "Byte Address", "Size [B]"
        ]
        table = [header]
        colalign = ("center", ) * len(header)

        for k, part in enumerate(partitions):
            for j, item in enumerate(part["items"]):
                granule = "64bit" if check_bool(part["secret"]) else "32bit"

                if check_bool(item["isdigest"]):
                    granule = "64bit"
                    name = "[{}](#Reg_{}_0)".format(item["name"],
                                                    item["name"].lower())
                elif check_bool(item["iszer"]):
                    granule = "64bit"
                    name = item["name"]
                else:
                    name = item["name"]

                zeroizable = "yes" if check_bool(part["zeroizable"]) else "no"

                if j == 0:
                    row = [
                        str(k), part["name"], str(part["size"]), zeroizable,
                        granule
                    ]
                else:
                    row = ["", "", "", "", granule]

                row.extend([
                    name, "0x{:03X}".format(check_int(item["offset"])),
                    str(item["size"])
                ])

                table.append(row)

        return tabulate(table,
                        headers="firstrow",
                        tablefmt="pipe",
                        colalign=colalign)

    @classmethod
    def create_description_table(cls, partitions: ConfigT) -> str:
        header = ["Partition", "Item", "Size [B]", "Description"]
        table = [header]
        # Everything column center aligned, except the descriptions.
        colalign = ["center"] * len(header)
        colalign[-1] = "left"

        for k, part in enumerate(partitions):
            for j, item in enumerate(part["items"]):
                if part["secret"] or part["name"] in {
                        "VENDOR_TEST", "LIFE_CYCLE"
                }:
                    continue

                name = None
                if check_bool(item["isdigest"]):
                    continue
                else:
                    name = item["name"]

                if j == 0:
                    row = [part["name"]]
                else:
                    row = [""]
                desc = " ".join(item.get("desc", "").split("\n"))
                row.extend([name, str(item["size"]), desc])

                table.append(row)

        return tabulate(table,
                        headers="firstrow",
                        tablefmt="pipe",
                        colalign=colalign)

    @classmethod
    def create_digests_table(cls, partitions: ConfigT) -> str:
        header = ["Digest Name", " Affected Partition", "Calculated by HW"]
        table = [header]
        colalign = ("center", ) * len(header)

        for part in partitions:
            if check_bool(part["hw_digest"]) or check_bool(part["sw_digest"]):
                is_hw_digest = "yes" if check_bool(part["hw_digest"]) else "no"
                for item in part["items"]:
                    if check_bool(item["isdigest"]):
                        name = "[{}](#Reg_{}_0)".format(
                            item["name"], item["name"].lower())
                        row = [name, part["name"], is_hw_digest]
                        table.append(row)
                        break
                else:
                    raise RuntimeError(
                        "Partition with digest does not contain a digest item")

        return tabulate(table,
                        headers="firstrow",
                        tablefmt="pipe",
                        colalign=colalign)

    def get_part(self, part_name) -> str:
        ''' Get partition by name, return None if it does not exist'''
        entry = self.part_dict.get(part_name)
        return (None if entry is None else
                self.config['partitions'][entry['index']])

    def get_item(self, part_name, item_name) -> str:
        ''' Get item by name, return None if it does not exist'''
        entry = self.part_dict.get(part_name)
        if entry is not None:
            idx = entry['items'].get(item_name, None)
            return (None if idx is None else
                    self.config['partitions'][entry['index']]['items'][idx])
        else:
            return None
