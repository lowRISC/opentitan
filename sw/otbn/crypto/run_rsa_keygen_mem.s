/* Copyright lowRISC contributors (OpenTitan project). */
/* Licensed under the Apache License, Version 2.0, see LICENSE for details. */
/* SPDX-License-Identifier: Apache-2.0 */

/**
 * DMEM layout for the `run_rsa_keygen` OTBN app.
 *
 * Bus-accessible DMEM (`.bss` + `.rodata`) is capped at 3072 bytes (`0xc00`),
 * and `.scratchpad` is capped at 1024 bytes.
 * Because `run_rsa_keygen` only runs modular exponentiation on prime
 * candidates up to 2048 bits (8 limbs = 256 bytes), `r1`, `r2`, `RR`, and
 * `work_buf` are sized to 256 bytes each in `.scratchpad`, leaving space in
 * `.bss` / `.rodata` for the masked trial-division constant tables.
 * During `gen_d` (modulus up to 4096 bits = 512 bytes), `RR` + `r1` and
 * `work_buf` + `r2` alias into contiguous 512-byte scratch buffers.
 */

.bss

/* RSA modulus (n), up to 4096 bits. */
.globl rsa_n
.balign 32
rsa_n:
.zero 512

/* First and second private exponent shares (d0, d1) up to 4096 bits,
 * aliased with rsa_g and rsa_h (512-bit auxiliary primes) during keygen,
 * and contiguous (n + 1)-limb working buffer `rsa_d` for `modinv_f4`. */
.globl rsa_d, rsa_d0, rsa_g, rsa_d1, rsa_h
.balign 32
rsa_d:
rsa_d0:
.zero 256
rsa_g:
.zero 256
rsa_d1:
.zero 256
rsa_h:
.zero 256

/* Secret RSA prime p (up to 2048 bits). */
.globl rsa_p
.balign 32
rsa_p:
.zero 256

/* Secret RSA prime q (up to 2048 bits). */
.globl rsa_q
.balign 32
rsa_q:
.zero 256

/* Primary 4096-bit computation buffer (used as 256B `r0` in `modexp` and
 * 512B `(p-1)*(q-1)` / `LCM` in `gen_d`, and 288B `p0`/`x0` in `trial_div`). */
.globl r0, inout
.balign 32
r0:
inout:
.zero 512

/* Control and status words exposed to Ibex. */
.globl mode, ok, rsa_e, mr_iter_p, mr_iter_q
.globl nlimbs_tmp, mr_iter_p_tmp, mr_iter_q_tmp
.globl fi_save_x26, fi_save_x27, fi_save_x28, mode_tmp
.balign 32
mode:
.zero 4
ok:
.zero 4
rsa_e:
.zero 4
mr_iter_p:
.zero 4
mr_iter_q:
.zero 4
nlimbs_tmp:
.zero 4
mr_iter_p_tmp:
.zero 4
mr_iter_q_tmp:
.zero 4
fi_save_x26:
.zero 4
fi_save_x27:
.zero 4
fi_save_x28:
.zero 4
mode_tmp:
.zero 4
.zero 16

.section .scratchpad

/* Montgomery constant RR (256B in `modexp`/`modload`).
 * Followed immediately by `r1` (256B), giving a contiguous 512B region so
 * `gen_d` can compute `(p - 1) * g` (up to 320B) in `RR` before `modinv_f4`
 * uses `r1` as its 32B temporary slot. During `trial_div`, `RR` aliases the
 * 512B `gamma` buffer. */
.balign 32
.globl RR
RR:
.zero 256

.globl r1
.balign 32
r1:
.zero 256

/* Working buffer (256B in `modexp`), followed immediately by `r2` (256B),
 * giving a contiguous 512B region so `work_buf_kgen` can hold `(q - 1) * h`
 * (up to 320B) in `gen_d` and `trial_div` can hold 288B `p1`/`x1`. */
.balign 32
.globl work_buf, work_buf_kgen
work_buf:
work_buf_kgen:
.zero 256

.globl r2
.balign 32
r2:
.zero 256
