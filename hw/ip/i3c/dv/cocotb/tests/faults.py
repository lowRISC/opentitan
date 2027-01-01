# Copyright lowRISC contributors (OpenTitan project).
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

"""Deliberate faults selected with run.py --fault (environment I3C_FAULT).

Checker mutations change an expectation or the bus checker itself; a correct
DUT then has to fail. Protocol faults change the external stimulus; the
spec-based checks have to catch the changed bus behavior. Runner faults make a
test skip or disappear; the runner verdict has to reject the run.
Each entry: (kind, test, regex for the whole message of the one AssertionError).
The messages are those a correct DUT gives, so a reversed comparison, another
transfer or another check does not count as detection.
"""
import os

FAULTS = {
    # Checker mutations, kept separate from protocol fault injection.
    "chk_payload": ("checker", "ctrl_sdr_write",
                    r"frame 1 \[Sr 0x1b/W ACK 0123456789abcdef55aafe T=\[[01, ]+\] P\]: "
                    r"payload != fe23456789abcdef55aafe"),
    "chk_parity": ("checker", "ctrl_sdr_write",
                   r"Bus checker errors: \['frame 1: parity: byte 0 0x01 T=0'"
                   r"(?:, 'frame \d+: parity: byte \d+ 0x[0-9a-f]{2} T=[01]')*\] \[.*\]"),
    "chk_tbit": ("checker", "ctrl_sdr_read",
                 r"frame 1 \[Sr 0x1b/R ACK fedcba9876543210aa5501 T=\[(?:1, ){10}0\] P\]: "
                 r"read T-bits \[(?:1, ){10}0\] != \[(?:0, ){10}1\]"),
    "chk_tid": ("checker", "ctrl_sdr_read", r"Response TID 3 != expected 4"),
    "chk_frame_count": ("checker", "ctrl_addr_nack", r"Bus frame count 8 != expected 6 \[.*\]"),
    # Protocol faults through the external target model.
    "peer_nack": ("protocol", "ctrl_sdr_write", r"Response status 0x5 != expected 0x0 \(TID 1\)"),
    "peer_corrupt": ("protocol", "ctrl_sdr_read",
                     r"Read data 01dcba9876543210aa5501 != expected fedcba9876543210aa5501"),
    "peer_short": ("protocol", "ctrl_sdr_read",
                   r"Response DATA_LENGTH 10 != expected 11 \(TID 3\)"),
    "chk_disec": ("checker", "ctrl_broadcast_disec",
                  r"frame 0 \[S 0x7e/W ACK 0101 T=\[0, 0\] P\]: payload != 0001"),
    "x_ibi_self_ack": ("protocol", "ctrl_ibi_unknown",
                       r"IBI checker errors: \['ACK bit: requester pulls SDA low'\] \[S b b"
                       r" b b b b b b b P\]"),
    "x_ibi_phase_ack": ("checker", "ctrl_ibi_phase",
                        r"IBI phase 30 ns, request 0 at [0-9]+\.[0-9]+ ns: IBI checker "
                        r"errors: \['ACK bit: DUT does not ACK'\] \[S b b b b b b b b b P\]"),
    # Runner faults.
    "skip": ("runner", "ctrl_sdr_write", "skipped"),
    "missing": ("runner", "ctrl_resp_interrupt", "missing"),
}
# Log lines that show the injection itself happened as intended.
EVIDENCE = {
    "peer_short": r"Fault peer_short: peer holds 10 of 11 bytes for TID 3$",
}


def active(name):
    selected = os.environ.get("I3C_FAULT", "")
    if selected and selected not in FAULTS:
        raise ValueError(f"Unknown I3C_FAULT {selected!r}")
    return selected == name
