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
    "x_wroc": ("checker", "ctrl_imm_wroc",
               r"Response TID 2 != expected 1"),
    "x_short_full": ("protocol", "ctrl_short_read",
                     r"Response DATA_LENGTH 8 != expected 5 \(TID 9\)"),
    "x_pad": ("checker", "ctrl_word_boundaries",
              r"frame 1 \[Sr 0x1b/W ACK e1e2e3 T=\[1, 1, 0\] P\]: payload != e1e2e300"),
    "x_rs_stop": ("checker", "ctrl_repeated_start",
                  r"frame 1 \[Sr 0x1b/W ACK deadbeef T=\[1, 0, 1, 0\] Sr\]: framing Sr\.\.P"),
    "x_peer_ack": ("protocol", "ctrl_write_nack_retry",
                   r"Response status 0x0 != expected 0x5 \(TID 1\)"),
    "rec_wroc_follow": ("checker", "ctrl_wroc_error",
                        r"Response TID 4 != expected 3"),
    "x_resp_order": ("checker", "ctrl_response_pressure",
                     r"frame 33 \[Sr 0x1b/W ACK 50 T=\[1\] P\]: payload != 51b4"),
    "x_reset_queue": ("checker", "ctrl_active_reset",
                      r"QUEUE_STATUS_LEVEL after reset 0x10 != 0x110"),
    "x_hciq_set": ("checker", "ctrl_queue_error",
                   r"BUFFER_STATUS 0x80000000 after empty response read != 0x0"),
    "rec_nack_len": ("checker", "ctrl_read_nack_length",
                     r"Response DATA_LENGTH 0 != expected 1 \(TID 2\)"),
    "rec_nack_rx": ("checker", "ctrl_read_nack_recovery",
                    r"RX DWORDs after read NACK 0 != expected 1"),
    "x_halt_nack": ("checker", "ctrl_halt_write",
                    r"frame 1 \[Sr 0x2b/W NACK  T=\[\] P\]: expected ACK"),
    "x_halt_reset_resume": ("checker", "ctrl_halt_reset",
                            r"HC_CONTROL after reset 0x40 != 0x40000040"),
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
