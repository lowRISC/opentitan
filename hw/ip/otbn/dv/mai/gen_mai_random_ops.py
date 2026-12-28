#!/usr/bin/env python3
# Copyright lowRISC contributors (OpenTitan project).
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0
'''Generate random OTBN programs that exercise the MAI (testpoint mai_random_ops).

Every block loads a MOD value and the four MAI input WSRs from a DMEM table and
runs one operation (secAdd, secAddMod, A2B or B2A). Blocks are grouped into
segments:
  - iso:   one operation, started, then BUSY polled, then the result read back.
  - chain: 2-4 operations run with the overlapping flow of the spec. Inputs for
           the next operation are refilled after INPUT_READY, the next operation
           is started after BUSY clears, and the previous result is read back
           after that START, at a random offset that straddles the point where
           the new operation overwrites the result WSRs.
  - hunt:  B2A with MOD in {1, 2}, repeated (bounded) until a zero element shows
           up in MAI_RES_S0, i.e. mask_mod == 0. Rejections are frequent here.
MAI_STATUS is sampled at many points and logged to DMEM, URND is sometimes read
back to expose random-value consumption. The ISS and RTL are compared by the
usual OTBN testbench machinery; the ISS additionally checks the unmasked result.

All operands are generated in the legal domain:
  - secAdd:    any 32-bit a and b (Boolean shares of each).
  - secAddMod: inp1 + inp2 < MOD (MOD >= 1), encoded as
               a + b = inp1 + inp2 + (2^32 - MOD) with Boolean shares of a, b.
  - A2B:       arithmetic shares a0, a1 < MOD (MOD >= 1).
  - B2A:       Boolean sharing of a secret a < MOD (MOD >= 1).
'''

import argparse
import os
import random
import sys
from typing import List, Tuple

M32 = (1 << 32) - 1
VEC = 8

# MAI_CTRL.OPERATION encodings, see dv/otbnsim/sim/mai_ispr.py.
OPS = {'secadd': 23, 'secaddmod': 12, 'a2b': 11, 'b2a': 16}

Elem = Tuple[int, int, int, int]  # in0_s0, in0_s1, in1_s0, in1_s1


def pick(rng: random.Random, weighted: List[Tuple[str, int]]) -> str:
    names = [n for n, _ in weighted]
    weights = [w for _, w in weighted]
    return rng.choices(names, weights)[0]


# --- MOD -------------------------------------------------------------------

def gen_mod(rng: random.Random, op: str) -> Tuple[str, int]:
    '''Return (class name, 32-bit MOD). MOD is >= 1 except sometimes for secAdd.'''
    cls = pick(rng, [('pow2', 2), ('pow2_plus1', 3), ('pow2_minus1', 2),
                     ('small', 2), ('max', 1), ('random', 3)])
    if cls == 'pow2':
        mod = 1 << rng.randrange(0, 32)
    elif cls == 'pow2_plus1':
        mod = (1 << rng.randrange(1, 32)) + 1
    elif cls == 'pow2_minus1':
        mod = (1 << rng.randrange(1, 33)) - 1
    elif cls == 'small':
        mod = rng.randrange(1, 4)
    elif cls == 'max':
        mod = M32
    else:
        mod = rng.randrange(1, 1 << 32)
    if op == 'secadd' and rng.random() < 0.1:
        # secAdd ignores MOD, so any value, even zero, is fine.
        cls, mod = 'zero_secadd_only', 0
    return cls, mod


def mod_wdr(rng: random.Random, mod: int) -> List[int]:
    '''MOD WDR words. Bits [255:32] are ignored by the MAI.'''
    upper_random = rng.random() < 0.5
    return [mod] + [rng.getrandbits(32) if upper_random else 0 for _ in range(VEC - 1)]


# --- Sharing helpers ---------------------------------------------------------

def make_bool_share(rng: random.Random, style: str, x: int) -> Tuple[int, int]:
    if style == 'zero':
        s0 = 0
    elif style == 'ones':
        s0 = M32
    else:
        s0 = rng.getrandbits(32)
    return s0, s0 ^ x


# --- Per-op element generators ---------------------------------------------

# The "fixed" constants of a block: the same value in all eight elements. They are never zero
# or the maximum value so that the class of the operand is really "fixed".
class Fixed:
    def __init__(self, rng: random.Random, mod: int) -> None:
        self.a = rng.choice([1, 2, 0x80000000, 0x55555555, rng.randrange(2, M32 - 1)])
        self.b = rng.choice([1, 2, 0x80000000, 0xAAAAAAAA, rng.randrange(2, M32 - 1)])
        # A fixed legal (inp1, inp2) pair for secAddMod with inp1 + inp2 in [1, MOD - 2].
        self.addmod = None
        if mod >= 3:
            s = rng.randrange(1, mod - 1)
            a = rng.randrange(0, s + 1)
            self.addmod = (a, s - a)
        # Fixed arithmetic shares for A2B (each below MOD).
        self.a2b = (rng.randrange(0, mod), rng.randrange(0, mod)) if mod >= 1 else (0, 0)
        # A fixed B2A secret in [1, MOD - 2].
        self.b2a = rng.randrange(1, mod - 1) if mod >= 3 else 0


KINDS = ['zero', 'ones', 'fixed', 'rand']


def secadd_val(rng: random.Random, kind: str, fixed: int) -> int:
    if kind == 'zero':
        return 0
    if kind == 'ones':
        return M32
    if kind == 'fixed':
        return fixed
    return rng.getrandbits(32)


def gen_secadd_pair(rng: random.Random, cls: str, fx: Fixed) -> Tuple[int, int]:
    '''cls is "<kind of a>_<kind of b>" or "carry".'''
    if cls == 'carry':
        return rng.choice([(M32, 1), (1, M32), (M32, M32), (0x7FFFFFFF, 1),
                           (0x80000000, 0x80000000), (0x80000000, 0x7FFFFFFF)])
    ka, kb = cls.split('_')
    return secadd_val(rng, ka, fx.a), secadd_val(rng, kb, fx.b)


def gen_secaddmod_pair(rng: random.Random, cls: str, fx: Fixed,
                       mod: int) -> Tuple[int, int]:
    '''Operands with inp1 + inp2 < MOD.'''
    if cls == 'zero':
        return 0, 0
    if cls == 'max':
        # Largest legal sum, MOD - 1.
        half = (mod - 1) // 2
        return rng.choice([(mod - 1, 0), (0, mod - 1), (mod - 1 - half, half)])
    if cls == 'fixed' and fx.addmod is not None:
        return fx.addmod
    s = rng.randrange(0, mod)
    a = rng.randrange(0, s + 1)
    return a, s - a


def gen_a2b_pair(rng: random.Random, cls: str, fx: Fixed, mod: int) -> Tuple[int, int]:
    '''Arithmetic shares a0, a1 < MOD, with a0 + a1 relative to MOD chosen by class.'''
    if cls == 'zero':
        return 0, 0
    if cls == 'share_max':
        # Largest shares: a0 + a1 = 2 * MOD - 2, which reduces to MOD - 2.
        return mod - 1, mod - 1
    if cls == 'value_max':
        # a0 + a1 = MOD - 1, the largest value (no reduction).
        a0 = rng.randrange(0, mod)
        return a0, mod - 1 - a0
    if cls == 'fixed':
        return fx.a2b
    if cls == 'eq' and mod >= 2:
        a0 = rng.randrange(1, mod)
        return a0, mod - a0
    if cls == 'gt' and mod >= 3:
        s = rng.randrange(mod + 1, 2 * mod - 1)
        a0 = rng.randrange(s - (mod - 1), mod)
        return a0, s - a0
    if cls == 'rand_any':
        return rng.randrange(0, mod), rng.randrange(0, mod)
    # 'lt' or fallback: sum < MOD
    s = rng.randrange(0, mod)
    a0 = rng.randrange(0, s + 1)
    return a0, s - a0


def gen_b2a_secret(rng: random.Random, cls: str, fx: Fixed, mod: int) -> int:
    if cls == 'zero':
        return 0
    if cls == 'max':
        return mod - 1
    if cls == 'fixed':
        return fx.b2a
    return rng.randrange(0, mod)


SECADD_CLASSES = [f'{a}_{b}' for a in KINDS for b in KINDS] + ['carry', 'mixed']
SECADDMOD_CLASSES = ['zero', 'max', 'fixed', 'rand', 'mixed']
A2B_CLASSES = ['zero', 'share_max', 'value_max', 'fixed', 'rand_any', 'lt', 'eq', 'gt', 'mixed']
B2A_CLASSES = ['zero', 'max', 'fixed', 'rand', 'mixed']
CLASSES = {'secadd': SECADD_CLASSES, 'secaddmod': SECADDMOD_CLASSES,
           'a2b': A2B_CLASSES, 'b2a': B2A_CLASSES}
# The classes that can be picked per element for a 'mixed' block.
MIXABLE = {k: [c for c in v if c != 'mixed'] for k, v in CLASSES.items()}


def gen_operands(rng: random.Random, op: str, cls: str, mod: int) -> Tuple[List[Elem], str]:
    '''Generate VEC elements of shares for one block. Returns (elements, share style).'''
    style = pick(rng, [('rand', 8), ('zero', 1), ('ones', 1)])
    fx = Fixed(rng, mod)
    elems = []
    for _ in range(VEC):
        ecls = rng.choice(MIXABLE[op]) if cls == 'mixed' else cls
        if op == 'secadd':
            a, b = gen_secadd_pair(rng, ecls, fx)
            in0 = make_bool_share(rng, style, a)
            in1 = make_bool_share(rng, style, b)
        elif op == 'secaddmod':
            i1, i2 = gen_secaddmod_pair(rng, ecls, fx, mod)
            target = i1 + i2 + (1 << 32) - mod
            assert 0 <= target <= M32
            a = rng.randrange(0, target + 1)
            in0 = make_bool_share(rng, style, a)
            in1 = make_bool_share(rng, style, target - a)
        elif op == 'a2b':
            in0 = gen_a2b_pair(rng, ecls, fx, mod)
            in1 = (rng.getrandbits(32), rng.getrandbits(32))  # unused by the op
        else:
            secret = gen_b2a_secret(rng, ecls, fx, mod)
            in0 = make_bool_share(rng, style, secret)
            in1 = (rng.getrandbits(32), rng.getrandbits(32))  # unused by the op
        elems.append((in0[0], in0[1], in1[0], in1[1]))
    return elems, style


# --- Code generation ---------------------------------------------------------

BLOCK_BYTES = 160       # MOD, IN0_S0, IN0_S1, IN1_S0, IN1_S1 (32 B each)
MAX_LOG = 96            # MAI_STATUS samples logged to DMEM (4 B each)
LATENCY = {'secadd': 7, 'secaddmod': 15, 'a2b': 15, 'b2a': 16}

# Offsets of the slots in a block. Results are stored over the (already
# dispatched) input slots.
OFF_RES_S0, OFF_RES_S1, OFF_URND = 32, 64, 96


class Block:
    '''One MAI operation with its operands.'''

    def __init__(self, rng: random.Random, op: str, hunt: bool = False) -> None:
        self.op = op
        if hunt:
            self.mod_cls, self.mod = 'hunt', rng.choice([1, 2])
            self.cls = 'rand'
        else:
            self.mod_cls, self.mod = gen_mod(rng, op)
            self.cls = rng.choice(CLASSES[op])
        self.elems, self.style = gen_operands(rng, op, self.cls, self.mod)
        self.mod_words = mod_wdr(rng, self.mod)
        self.ctrl_first = rng.random() < 0.3
        self.write_unused_in1 = op in ('secadd', 'secaddmod') or rng.random() < 0.5
        self.read_urnd = rng.random() < 0.4
        self.ctrl_op = OPS[op] << 1

    def comment(self, tag: str) -> str:
        return (f'  /* {tag}: op={self.op} mod={self.mod:#x} ({self.mod_cls}) '
                f'operands={self.cls} shares={self.style} ctrl_first={self.ctrl_first} */')

    def data(self) -> List[str]:
        out = ['.balign 32',
               f"/* {'hunt' if self.mod_cls == 'hunt' else self.op} */",
               '  .word ' + ', '.join(f'{w:#010x}' for w in self.mod_words)]
        for lane in range(4):
            out.append('  .word ' + ', '.join(f'{e[lane]:#010x}' for e in self.elems))
        return out


class Gen:
    def __init__(self, rng: random.Random) -> None:
        self.rng = rng
        self.c: List[str] = []
        self.log_count = 0
        self.labels = 0

    def emit(self, *lines: str) -> None:
        self.c.extend(lines)

    # -- small helpers --
    def sample_status(self) -> None:
        '''Read MAI_STATUS; log it to DMEM while there is room.'''
        if self.log_count < MAX_LOG:
            self.emit('  csrrs x9, MAI_STATUS, x0', '  sw x9, 0(x6)', '  addi x6, x6, 4')
            self.log_count += 1
        else:
            self.emit('  csrrs x9, MAI_STATUS, x0')

    def filler(self, n: int) -> None:
        '''n slots of filler: NOPs, plain status reads and logged status reads.'''
        for _ in range(n):
            r = self.rng.random()
            if r < 0.6:
                self.emit('  nop')
            elif r < 0.8:
                self.emit('  csrrs x9, MAI_STATUS, x0')
            else:
                self.sample_status()

    def load_block(self) -> None:
        '''Load MOD, IN0_S0, IN0_S1, IN1_S0, IN1_S1 of the block at x5 into w0..w4.'''
        self.emit('  li x4, 0')
        for k in range(5):
            self.emit(f'  bn.lid x4++, {32 * k}(x5)')

    def write_inputs(self, b: Block) -> None:
        self.emit('  bn.wsrw MAI_IN0_S0, w1', '  bn.wsrw MAI_IN0_S1, w2')
        if b.write_unused_in1:
            self.emit('  bn.wsrw MAI_IN1_S0, w3', '  bn.wsrw MAI_IN1_S1, w4')

    def start(self, b: Block) -> None:
        self.emit(f'  li x10, {b.ctrl_op | 1:#x}', '  csrrw x0, MAI_CTRL, x10')

    def read_results(self, base_off: int, gap: int) -> None:
        '''Read both result shares (dummy instructions between), store at x5+base_off.'''
        self.emit('  bn.wsrr w5, MAI_RES_S0')
        self.emit(*(['  nop'] * gap))
        self.emit('  bn.wsrr w6, MAI_RES_S1')
        self.emit('  li x4, 5',
                  f'  bn.sid x4++, {base_off + OFF_RES_S0}(x5)',
                  f'  bn.sid x4, {base_off + OFF_RES_S1}(x5)')

    def read_urnd(self, base_off: int) -> None:
        self.emit('  bn.wsrr w7, URND', '  li x4, 7', f'  bn.sid x4, {base_off + OFF_URND}(x5)')

    # -- segments --
    def iso(self, i: int, b: Block) -> None:
        rng = self.rng
        self.emit(b.comment(f'segment {i}: iso'))
        self.load_block()
        self.emit('  jal x1, _poll_busy', '  bn.wsrw MOD, w0')
        if b.ctrl_first:
            self.emit(f'  li x10, {b.ctrl_op:#x}', '  csrrw x0, MAI_CTRL, x10')
        self.emit('  jal x1, _poll_ready_for_inputs')
        self.write_inputs(b)
        self.sample_status()
        self.start(b)
        self.sample_status()
        self.filler(rng.randrange(0, 30))
        self.emit('  jal x1, _poll_busy')
        self.sample_status()
        self.filler(rng.randrange(0, 4))
        self.read_results(0, rng.randrange(1, 4))
        if b.read_urnd:
            self.read_urnd(0)
        self.emit('  addi x5, x5, 160')
        self.filler(rng.randrange(0, 4))
        self.emit('')

    def chain(self, i: int, blocks: List[Block]) -> None:
        rng = self.rng
        first = blocks[0]
        self.emit(f'  /* segment {i}: chain of {len(blocks)} */')
        self.emit(first.comment('  op 0'))
        self.load_block()
        self.emit('  jal x1, _poll_busy', '  bn.wsrw MOD, w0')
        if first.ctrl_first:
            self.emit(f'  li x10, {first.ctrl_op:#x}', '  csrrw x0, MAI_CTRL, x10')
        self.emit('  jal x1, _poll_ready_for_inputs')
        self.write_inputs(first)
        self.start(first)
        self.sample_status()
        prev = first
        for j, b in enumerate(blocks[1:], start=1):
            self.emit(b.comment(f'  op {j}'))
            self.emit('  addi x5, x5, 160')
            self.load_block()
            self.filler(rng.randrange(0, 12))
            # Refill only once the previous operation has dispatched all inputs.
            self.emit('  jal x1, _poll_ready_for_inputs')
            self.write_inputs(b)
            self.sample_status()
            self.filler(rng.randrange(0, 12))
            # Start the next operation only once BUSY is clear.
            self.emit('  jal x1, _poll_busy', '  bn.wsrw MOD, w0')
            if b.ctrl_first:
                self.emit(f'  li x10, {b.ctrl_op:#x}', '  csrrw x0, MAI_CTRL, x10')
            self.start(b)
            self.sample_status()
            # Read the previous result at an offset that is inside the window
            # (before the new op's first result) or just outside it.
            if rng.random() < 0.5:
                offset = max(0, LATENCY[b.op] + rng.randrange(-5, 6))
            else:
                offset = rng.randrange(0, 30)
            self.emit(f'  /* read of op {j - 1} result {offset} nops after START of op {j} '
                      f'(first new result after ~{LATENCY[b.op]} cycles) */')
            self.emit(*(['  nop'] * offset))
            self.read_results(-BLOCK_BYTES, rng.randrange(1, 5))
            if prev.read_urnd:
                self.read_urnd(-BLOCK_BYTES)
            self.sample_status()
            prev = b
        # Last operation of the chain: wait for it and read it back.
        self.filler(rng.randrange(0, 20))
        self.emit('  jal x1, _poll_busy')
        self.sample_status()
        self.filler(rng.randrange(0, 4))
        self.read_results(0, rng.randrange(1, 4))
        if prev.read_urnd:
            self.read_urnd(0)
        self.emit('  addi x5, x5, 160')
        self.filler(rng.randrange(0, 4))
        self.emit('')

    def hunt(self, i: int, b: Block) -> None:
        '''Repeat B2A with a tiny MOD until MAI_RES_S0 has a zero lane (mask_mod == 0).'''
        self.labels += 1
        n = self.labels
        retries = 8
        self.emit(b.comment(f'segment {i}: hunt for mask_mod == 0 (B2A, up to {retries} tries)'))
        self.load_block()
        self.emit('  jal x1, _poll_busy', '  bn.wsrw MOD, w0',
                  '  jal x1, _poll_ready_for_inputs')
        self.write_inputs(b)
        self.emit(f'  li x11, {retries}', f'_hunt_{n}:',
                  '  jal x1, _poll_busy',
                  '  jal x1, _poll_ready_for_inputs')
        self.start(b)
        self.emit('  jal x1, _poll_busy')
        self.sample_status()
        self.emit('  bn.wsrr w5, MAI_RES_S0', '  nop', '  bn.wsrr w6, MAI_RES_S1')
        if b.read_urnd:
            self.emit('  bn.wsrr w7, URND')
        self.emit('  la x12, hunt_scratch', '  li x4, 5', '  bn.sid x4, 0(x12)')
        for lane in range(8):
            self.emit(f'  lw x13, {4 * lane}(x12)', f'  beq x13, x0, _hunt_{n}_done')
        self.emit('  addi x11, x11, -1', f'  bne x11, x0, _hunt_{n}', f'_hunt_{n}_done:')
        self.emit('  li x4, 5', f'  bn.sid x4++, {OFF_RES_S0}(x5)',
                  f'  bn.sid x4, {OFF_RES_S1}(x5)')
        if b.read_urnd:
            self.emit('  li x4, 7', f'  bn.sid x4, {OFF_URND}(x5)')
        self.emit('  addi x5, x5, 160', '')


def gen_program(seed: int, nblocks: int) -> str:
    rng = random.Random(seed)
    g = Gen(rng)

    # Plan the segments: one hunt block, the rest split into iso/chain segments.
    plan: List[List[Block]] = []
    remaining = nblocks - 1
    while remaining > 0:
        if rng.random() < 0.25:
            n = 1
        else:
            n = min(remaining, rng.choice([2, 2, 3, 4]))
        plan.append([Block(rng, rng.choice(list(OPS))) for _ in range(n)])
        remaining -= n
    plan.insert(rng.randrange(0, len(plan) + 1), [Block(rng, 'b2a', hunt=True)])

    for i, seg in enumerate(plan):
        if seg[0].mod_cls == 'hunt':
            g.hunt(i, seg[0])
        elif len(seg) == 1:
            g.iso(i, seg[0])
        else:
            g.chain(i, seg)

    lines = [
        '/* Copyright lowRISC contributors (OpenTitan project). */',
        '/* Licensed under the Apache License, Version 2.0, see LICENSE for details. */',
        '/* SPDX-License-Identifier: Apache-2.0 */',
        '',
        f'/* Generated by gen_mai_random_ops.py, seed {seed}, {nblocks} blocks. Do not edit. */',
        '',
        '.globl main',
        '.text',
        'main:',
        '  la x5, mai_blocks',
        '  la x6, status_log',
        '',
    ]
    lines += g.c
    lines += [
        '  ecall',
        '',
        '/* Polls MAI_STATUS.BUSY until clear. Clobbers x2. */',
        '_poll_busy:',
        '  csrrs x2, MAI_STATUS, x0',
        '  andi x2, x2, 0x1',
        '  bne x2, x0, _poll_busy',
        '  ret',
        '',
        '/* Polls MAI_STATUS.INPUT_READY until set. Clobbers x2. */',
        '_poll_ready_for_inputs:',
        '  csrrs x2, MAI_STATUS, x0',
        '  andi x2, x2, 0x2',
        '  beq x2, x0, _poll_ready_for_inputs',
        '  ret',
        '',
        '.data',
        '.balign 32',
        'mai_blocks:',
    ]
    for seg in plan:
        for b in seg:
            lines += b.data()
    lines += [
        '',
        '.balign 32',
        'hunt_scratch:',
        '  .zero 32',
        '',
        '.balign 32',
        'status_log:',
        f'  .zero {4 * MAX_LOG}',
    ]
    return '\n'.join(lines) + '\n'


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__.split('\n')[0])
    parser.add_argument('--seed', type=int, default=1)
    parser.add_argument('--count', type=int, default=1,
                        help='Number of programs (seeds seed .. seed+count-1)')
    parser.add_argument('--blocks', type=int, default=16,
                        help='Operations per program (>= 2). Each uses 160 B of DMEM.')
    parser.add_argument('--outdir', required=True)
    args = parser.parse_args()

    if args.blocks < 2:
        print('Need at least 2 blocks (one is the B2A hunt).', file=sys.stderr)
        return 1
    if args.blocks * BLOCK_BYTES + 32 + 4 * MAX_LOG > 3900:
        print('Too many blocks for the 4 KiB DMEM.', file=sys.stderr)
        return 1
    os.makedirs(args.outdir, exist_ok=True)
    for seed in range(args.seed, args.seed + args.count):
        path = os.path.join(args.outdir, f'mai_random_ops_{seed}.s')
        with open(path, 'w') as f:
            f.write(gen_program(seed, args.blocks))
    return 0


if __name__ == '__main__':
    sys.exit(main())
