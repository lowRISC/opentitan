# KMAC HWIP Technical Specification
<!-- BEGIN CMDGEN util/mdbook_regression_links.py --hjson hw/ip/kmac/data/kmac.hjson --top earlgrey -->
| Regression | Version | [Stages](https://opentitan.org/book/doc/project_governance/development_stages.html) | Results |
|-|-|-|-|
 [`kmac_masked`](https://dashboard.reports.lowrisc.org/opentitan/earlgrey/dashboard.html) | 3.0.0 | D1, V0 | ![](https://dashboard.reports.lowrisc.org/opentitan/earlgrey/badge/kmac_masked/test.svg) ![](https://dashboard.reports.lowrisc.org/opentitan/earlgrey/badge/kmac_masked/passing.svg) ![](https://dashboard.reports.lowrisc.org/opentitan/earlgrey/badge/kmac_masked/functional.svg) ![](https://dashboard.reports.lowrisc.org/opentitan/earlgrey/badge/kmac_masked/code.svg) |
 [`kmac_unmasked`](https://dashboard.reports.lowrisc.org/opentitan/earlgrey/dashboard.html) | 3.0.0 | D1, V0 | ![](https://dashboard.reports.lowrisc.org/opentitan/earlgrey/badge/kmac_unmasked/test.svg) ![](https://dashboard.reports.lowrisc.org/opentitan/earlgrey/badge/kmac_unmasked/passing.svg) ![](https://dashboard.reports.lowrisc.org/opentitan/earlgrey/badge/kmac_unmasked/functional.svg) ![](https://dashboard.reports.lowrisc.org/opentitan/earlgrey/badge/kmac_unmasked/code.svg) |

This IP has been taped out in Earl Grey 1.0.0. The corresponding documentation and regression results can be found [here](https://opentitan.org/earlgrey_1.0.0/book/hw/ip/kmac/index.html).

<!-- END CMDGEN -->

# Overview

This document specifies the Keccak Message Authentication Code (KMAC) and Secure Hashing Algorithm 3 (SHA3) hardware IP functionality.
This module conforms to the OpenTitan guideline for peripheral device functionality.
See that document for integration overview within the broader OpenTitan top level system.

## Features

- Support for SHA3-224, 256, 384, 512, SHAKE[128, 256] and cSHAKE[128, 256]
- Support byte-granularity on input message
- Support 128b, 192b, 256b, 384b, 512b of the secret key length in KMAC mode
- Support arbitrary output length for SHAKE, cSHAKE, KMAC
- Support customization input string S, and function-name N up to 36 bytes total
- 64b x 10 depth Message FIFO
- First-order masking of the Keccak core using domain-oriented masking (DOM) to deter side-channel analysis (SCA), can optionally be disabled using compile-time Verilog parameters (for more details see [Keccak Round below](doc/theory_of_operation.md#keccak-round))
- 1600b of internal state (internally represented in two shares if masking is enabled)
- Peak performance of the Keccak core (at 100 MHz):
  - SHA3-224: 3.43 B/cycle, 2.74 Gbit/s (masking disabled) - 1.26 B/cycle, 1.01 Gbit/s (DOM)
  - SHA3-512: 2.18 B/cycle, 1.75 Gbit/s (masking disabled) - 0.69 B/cycle, 549 Mbit/s (DOM)
- Support for saving and restoring the internal state to enable interleaving different message streams

## Supported Parameter Sets

A top can set the following parameters of KMAC.

| Parameter            | Default                               | Description                                                                                                                                                                                     |
|:---------------------|:--------------------------------------|:------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------|
| `EnMasking`          | 1                                     | If 1, the Keccak core and the key are masked with two shares. See [Masking](doc/theory_of_operation.md#masking).                                                                                |
| `EnFullKmac`         | 1                                     | If 0, the keyed MAC is removed and only SHA3, SHAKE and cSHAKE remain. Requires `EnMasking` to be 0. See [Stripped-Down Configuration](doc/theory_of_operation.md#stripped-down-configuration). |
| `SwKeyMasked`        | 0                                     | If 1 and `EnMasking` is 0, SW provides the key in two shares. If 0 and `EnMasking` is 0, share 1 of the SW key is ignored. No effect if `EnMasking` is 1.                                       |
| `SecCmdDelay`        | 0                                     | If greater than 0, a second SW command is buffered and applied this many cycles after the first one. For side-channel analysis only. Must be 0 in a production design.                          |
| `SecIdleAcceptSwMsg` | 0                                     | If 1, the message FIFO accepts SW message data while the block is idle, before the Start command. For side-channel analysis only. Must be 0 in a production design.                             |
| `NumAppIntf`         | 4                                     | Number of application interfaces.                                                                                                                                                               |
| `AppCfg`             | KeyMgr, LcCtrl, RomCtrl, OTBN         | Configuration of each application interface. See [Application Interfaces](doc/theory_of_operation.md#application-interfaces).                                                                   |
| `AppIdxKeyMgr`       | 0                                     | Index of the key manager application interface. Only this interface may use a sensitive sideloaded key.                                                                                         |

The following parameter sets are verified at block level.
All of them use the default values of `SwKeyMasked`, `NumAppIntf`, `AppCfg`, `AppIdxKeyMgr`, `SecCmdDelay` and `SecIdleAcceptSwMsg`.

| Parameter set                | `EnMasking` | `EnFullKmac` |
|:-----------------------------|:------------|:-------------|
| Masked (`kmac_masked`)       | 1           | 1            |
| Unmasked (`kmac_unmasked`)   | 0           | 1            |
| Stripped (`kmac_stripped`)   | 0           | 0            |

## Random Netlist Constants

KMAC has the following random netlist constants.

| Parameter               | Description                                                |
|:------------------------|:-----------------------------------------------------------|
| `RndCnstLfsrSeed`       | Default seed of the PRNG.                                  |
| `RndCnstLfsrPerm`       | Permutation applied to the PRNG output.                    |
| `RndCnstBufferLfsrSeed` | Reset value of the buffer stage at the output of the PRNG. |
| `RndCnstMsgPerm`        | Permutation applied to the message masking LFSR output.    |

The default values in `kmac_pkg` are public and must not be used in a production netlist.
The testing seeds in the repository are public as well.
See [Random Netlist Constants Generation for Tapeout](../../../util/topgen/README.md#random-netlist-constants-generation-for-tapeout) for how to generate the constants for a tapeout.

## Synthesis Requirements

KMAC relies on hardened primitives for its side-channel and fault countermeasures, such as the DOM AND gadgets of the masked Keccak core and the anchor buffers of the application interface.
Synthesis must preserve them as described in [Important synthesis constraints to keep important redundant constructs](../prim/README.md#important-synthesis-constraints-to-keep-important-redundant-constructs).

## Description

The KMAC module is a Keccak based message authentication code generator to check the integrity of an incoming message and a signature signed with the same secret key.
The secret key length can vary up to 512 bits.

The KMAC generates at most 1600 bits of the digest value at a time which can be read from the STATE memory region.
There's a way for the software to read more digest values by manually running the Keccak rounds.
The details of the operation are described in the [SHA3 specification, FIPS 202](https://csrc.nist.gov/publications/detail/fips/202/final) known as _sponge construction_.

The KMAC HWIP also performs the SHA3 hash functions without the authentication, whose purpose is to check the correctness of the received message.
The KMAC IP supports various SHA3 hashing functions including SHA3 Extended Output Function (XOF) known as SHAKE functions.

The KMAC HWIP implements a defense mechanism to deter SCA attacks.
It is expected to protect against 1st-order SCA attacks by implementing masked storage and [Domain-Oriented Masking (DOM)](https://eprint.iacr.org/2017/395.pdf) inside the Keccak function.
