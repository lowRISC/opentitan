#!/usr/bin/env python3
# Copyright lowRISC contributors (OpenTitan project).
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0
"""Speedup and functional benchmark tests for masked RSA trial division."""

import os
import random
import sys
import unittest

_SRCDIR = os.environ.get('TEST_SRCDIR')
if _SRCDIR:
    sys.path.insert(0, os.path.join(_SRCDIR, '_main/hw/ip/otbn/dv/otbnsim'))
    sys.path.insert(0, os.path.join(_SRCDIR, '_main/hw/ip/otbn/util'))
    sys.path.insert(0, os.path.join(_SRCDIR, '_main/util'))

from sim.load_elf import load_elf
from sim.standalonesim import StandaloneSim
from sim.state import FsmState

SMALL_ODD_PRIMES = (
    3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41,
    43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97,
)


def _find_elf() -> str:
    srcdir = os.environ.get('TEST_SRCDIR')
    candidates = []
    if srcdir:
        candidates.append(
            os.path.join(srcdir, '_main/sw/otbn/crypto/tests/rsa_speedup_bench.elf')
        )
    candidates.append('sw/otbn/crypto/tests/rsa_speedup_bench.elf')
    for path in candidates:
        if os.path.exists(path):
            return path
    raise FileNotFoundError(f'Could not locate rsa_speedup_bench.elf in {candidates}')


class SeededStandaloneSim(StandaloneSim):
    """StandaloneSim with reproducible RND and URND streams per run."""

    def __init__(self, rng: random.Random):
        super().__init__()
        self._rng = rng

    def run(self, verbose: bool = False, dump_file=None) -> int:
        insn_count = 0
        self.state.complete_init_sec_wipe()
        while True:
            if self.state.ext_regs.read('RND_REQ', True):
                self.state.wsrs.RND.set_unsigned(self._rng.getrandbits(256), False, False)
            if not self.state.wsrs.URND.running:
                self.state.wsrs.URND.set_seed([self._rng.getrandbits(64) for _ in range(4)])

            self.step(verbose)
            insn_count += 1

            if self.state.get_fsm_state() in [FsmState.IDLE, FsmState.LOCKED]:
                if dump_file is not None:
                    self.dump_regs(dump_file)
                break
        return insn_count


class RsaTrialDivSpeedupTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.elf_path = _find_elf()

    def _run_bench(
        self,
        mode: int,
        nlimbs: int,
        seed: int = 1,
        rsa_n_int: int = None,
    ) -> tuple:
        rng = random.Random(seed)
        sim = SeededStandaloneSim(rng)
        exp_end_addr = load_elf(sim, self.elf_path)
        sim.load_dmem_vars({
            'mode': mode.to_bytes(4, 'little'),
            'nlimbs_tmp': nlimbs.to_bytes(4, 'little'),
        })
        if rsa_n_int is not None:
            sim.load_dmem_vars({'rsa_n': rsa_n_int.to_bytes(nlimbs * 32, 'little')})
        sim.state.ext_regs.commit()
        sim.start(False)
        insns = sim.run(verbose=False)
        if exp_end_addr is not None:
            self.assertEqual(sim.state.pc, exp_end_addr)
        self.assertGreater(insns, 10)
        err_bits = sim.state.ext_regs.read('ERR_BITS', False)
        self.assertEqual(err_bits, 0, f'OTBN ERR_BITS non-zero: {err_bits:#x}')
        ok_val = self._read_dmem_uint(sim, 'ok', 1)
        cand = self._read_dmem_uint(sim, 'rsa_n', nlimbs * 8)
        return ok_val, insns, cand

    @staticmethod
    def _read_dmem_uint(sim: StandaloneSim, symbol: str, num_words: int) -> int:
        base = sim.symbols[symbol]
        val = 0
        for i in range(num_words):
            word = sim.state.dmem.load_u32(base + 4 * i)
            if word is not None:
                val |= word << (32 * i)
        return val

    def test_single_composite_rejection_rsa2048(self) -> None:
        """Compare 1024-bit (N=4) composite rejection: trial_div vs fermat_test."""
        nlimbs = 4
        bits = nlimbs * 256
        # Construct a 1024-bit candidate with top 2 bits == 3, low 3 bits == 7,
        # divisible by 73 (smallest prime in Group 0 Qa).
        base = (3 << (bits - 2)) | 7
        rem = base % 73
        # Add k * 8 * k_inv so candidate stays == 7 (mod 8) and becomes divisible by 73.
        delta = ((-rem) * pow(8, -1, 73)) % 73
        composite = base + delta * 8
        self.assertEqual(composite & 7, 7)
        self.assertEqual(composite >> (bits - 2), 3)
        self.assertEqual(composite % 73, 0)

        ok_td, insns_td, _ = self._run_bench(
            mode=3, nlimbs=nlimbs, seed=10, rsa_n_int=composite
        )
        self.assertEqual(ok_td, 0, 'trial_div failed to reject multiple of 73')

        ok_fermat, insns_fermat, _ = self._run_bench(
            mode=4, nlimbs=nlimbs, seed=10, rsa_n_int=composite
        )
        self.assertEqual(ok_fermat, 0, 'fermat_test failed to reject multiple of 73')

        speedup = insns_fermat / insns_td
        print(
            f'\n[RSA-2048 N=4 Single Composite Rejection]\n'
            f'  trial_div        : {insns_td:,} OTBN insns\n'
            f'  fermat_test      : {insns_fermat:,} OTBN insns\n'
            f'  rejection speedup: {speedup:,.1f}x',
            flush=True,
        )
        self.assertGreater(speedup, 500.0)

    def test_empirical_rejection_rate_rsa2048(self) -> None:
        """Measure empirical rejection rate & correctness on 100 random 1024-bit masked candidates."""
        nlimbs = 4
        bits = nlimbs * 256
        trials = 100
        rejected = 0
        total_insns_rej = 0
        total_insns_pass = 0

        for idx in range(trials):
            ok_td, insns, cand = self._run_bench(mode=2, nlimbs=nlimbs, seed=1000 + idx)
            if ok_td == 0:
                rejected += 1
                total_insns_rej += insns
            else:
                total_insns_pass += insns
                self.assertEqual(cand & 7, 7)
                self.assertEqual(cand >> (bits - 2), 3)
                for q in SMALL_ODD_PRIMES:
                    self.assertNotEqual(
                        cand % q, 0, f'Survivor at seed {1000 + idx} divisible by {q}'
                    )

        rej_rate = rejected / trials
        mean_insns = (total_insns_rej + total_insns_pass) / trials
        print(
            f'\n[RSA-2048 N=4 Empirical Filter Rate ({trials} i.i.d. candidates)]\n'
            f'  rejected         : {rejected}/{trials} ({100 * rej_rate:.1f}%, theoretical 75.9%)\n'
            f'  mean insns/cand  : {mean_insns:,.1f} OTBN insns',
            flush=True,
        )
        self.assertGreaterEqual(rej_rate, 0.60)
        self.assertLessEqual(rej_rate, 0.90)

    def test_candidate_loop_speedup_rsa1024(self) -> None:
        """Compare end-to-end 512-bit (N=2) candidate loop: baseline vs masked trial division."""
        nlimbs = 2
        num_cands = 6
        seeds = [2026 + i for i in range(num_cands)]

        base_total_insns = 0
        for s in seeds:
            _, insns, _ = self._run_bench(mode=5, nlimbs=nlimbs, seed=s)
            base_total_insns += insns

        td_total_insns = 0
        td_rejected = 0
        td_survivors = 0
        for s in seeds:
            _, insns_step, _ = self._run_bench(mode=6, nlimbs=nlimbs, seed=s)
            td_total_insns += insns_step
            if insns_step < 50_000:
                td_rejected += 1
            else:
                td_survivors += 1

        speedup = base_total_insns / td_total_insns
        print(
            f'\n[RSA-1024 N=2 Candidate Loop Batch ({num_cands} candidates)]\n'
            f'  baseline (no trial div) : {base_total_insns:,} OTBN insns\n'
            f'  with masked trial div   : {td_total_insns:,} OTBN insns '
            f'({td_rejected}/{num_cands} skipped Fermat, {td_survivors} tested)\n'
            f'  measured batch speedup  : {speedup:.2f}x',
            flush=True,
        )
        self.assertGreater(td_rejected, 0)
        self.assertGreater(speedup, 1.8)


if __name__ == '__main__':
    unittest.main()
