# Programmer's Guide

Software will mostly interact with the ROM controller by fetching code or loading data from ROM.
For this, the block looks like a block of memory, accessible through a TL-UL window.
However, there are a few registers that are accessible.
Other than the standard [`ALERT_TEST`](registers.md#alert_test) register, all are read-only.

The [`FATAL_ALERT_CAUSE`](registers.md#fatal_alert_cause) register might change value during operations (if an alert is signalled), but the other registers will all have fixed values by the time any software runs.

When scrambling is enabled, software can read the computed ROM digest from [`DIGEST_0`](registers.md#digest) through [`DIGEST_7`](registers.md#digest).
The ROM also contains an expected ROM digest.
Unlike the rest of the contents of ROM, the data of this digest isn't scrambled, because the checker compares the stored words directly with the digest that KMAC computes.
As such, software can't read it through the standard ROM interface: a bus read tries to unscramble each word, and the check bits are chosen so that the result has invalid ECC.
In case software needs access to this value, it can be read at [`EXP_DIGEST_0`](registers.md#exp_digest) through [`EXP_DIGEST_7`](registers.md#exp_digest).

## Device Interface Functions (DIFs)

- [Device Interface Functions](../../../../sw/device/lib/dif/dif_rom_ctrl.h)
