// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0
{
  name: "pinmux"
  // Each testpoint lists its requirement IDs in features.
  // The register_block testpoint depends on the proposed CSR checker extensions.
  // Runs keep both partitions powered and out of isolation, with both clocks running.
  // Resets apply at startup.
  // Structure checks trace reset connectivity.
  import_testplans: ["hw/dv/tools/dvsim/testplans/fpv_csr_testplan.hjson"]
  testpoints: [
<%\
# The English Breakfast chip targets assign JTAG roles to DIO pads outside the IP config.
has_dio_jtag_pads = enable_strap_sampling and topname == "englishbreakfast"

i3c_input_partitions = {port["name"]: port["partition"] for port in mio_periph_ins}
has_shared_i3c0 = all(i3c_input_partitions.get(f"i3c0_{wire}") == "both" for wire in ("scl", "sda"))
has_secondary_i3c1 = all(i3c_input_partitions.get(f"i3c1_{wire}") == "secondary" for wire in ("scl", "sda"))
%>\
    {
      name: input_select
      desc: '''**MIO routing**

            The MIO checks cover [constant and allowed pad selections][req-constant-and-pad-selections] and inputs forced to zero while the receiving partition is powered and out of isolation.
% if enable_strap_sampling:
            The zero cases include [pads under JTAG override][req-terms-used-in-the-tap-select].
% endif

            | Check and planned assertion                                                  | Kind    | Requirements                                   |
            | ---                                                                          | ---     | ---                                            |
            | Constant 0 selection: `assert_InSel_Constant0Selection`                      | forward | [REQ_IN_01][req-constant-and-pad-selections]   |
            | Constant 1 selection: `assert_InSel_Constant1Selection`                      | forward | [REQ_IN_02][req-constant-and-pad-selections]   |
            | Selected pad drives the input: `assert_InSel_SelectedPadDrivesInput`         | both    | [REQ_IN_03a][req-constant-and-pad-selections]  |
            | Out-of-range selection returns 0: `assert_InSel_InvalidSelReturns0`          | forward | [REQ_IN_04][req-inputs-forced-to-zero]  |
% if enable_strap_sampling:
            | JTAG pad masked while a TAP is enabled: `assert_InSel_MaskedWhileTapEnabled` | forward | [REQ_IN_03b][req-inputs-forced-to-zero] |
% endif

            **DIO routing**

            DIO inputs follow fixed pad routes while their partitions are powered and out of isolation.
% if has_dio_jtag_pads:
            Under those conditions, JTAG override forces the input to zero.
% endif

            | Check and planned assertion                               | Kind | Requirements                |
            | ---                                                       | ---  | ---                         |
            | DIO input follows its pad: `assert_InSel_DioInFollowsPad` | both | [REQ_IN_05][req-dio-inputs] |
% if has_dio_jtag_pads:
            | JTAG override masks the DIO input: `assert_InSel_DioJtagMaskReturns0` | forward | [REQ_IN_09][req-dio-inputs] |
% endif
% if has_shared_i3c0 or has_secondary_i3c1:

            **Shared I3C selectors**

            The I3C routes include reset selections through the first accepted selector write.
            The checks apply while each receiving partition is powered and out of isolation.

            | Check and planned assertion                                                                                                | Kind   | Requirements                                 |
            | ---                                                                                                                        | ---    | ---                                          |
    % if has_shared_i3c0:
            | I3C0 primary SCL and SDA follow their shared selectors: `assert_InSel_I3c0PrimaryMatchesSel`                               | both   | [REQ_IN_08a][req-shared-i3c-input-selection] |
            | I3C0 secondary SCL and SDA follow their shared selectors: `assert_InSel_I3c0SecondaryMatchesSel`                           | both   | [REQ_IN_08a][req-shared-i3c-input-selection] |
            | I3C0 primary SCL and SDA follow their reset selections: `assert_InSel_I3c0PrimaryPostResetMatchesSel` | stable | [REQ_IN_08a][req-shared-i3c-input-selection] |
            | I3C0 secondary SCL and SDA follow their reset selections: `assert_InSel_I3c0SecondaryPostResetMatchesSel` | stable | [REQ_IN_08a][req-shared-i3c-input-selection] |
    % endif
    % if has_secondary_i3c1:
            | I3C1 secondary outputs follow the SCL and SDA selectors: `assert_InSel_I3c1SecondaryMatchesSel`                            | both   | [REQ_IN_08b][req-shared-i3c-input-selection] |
            | I3C1 secondary SCL and SDA follow their reset selections: `assert_InSel_I3c1SecondaryPostResetMatchesSel` | stable | [REQ_IN_08b][req-shared-i3c-input-selection] |
    % endif
% endif

            **Covers**

            Covers reach a first write that changes the reset selection, constant and pad selections, and out-of-range encodings.
% if enable_strap_sampling:
            They also select an allowed MIO pad with a high input under JTAG override${" on TRST_N" if topname == "englishbreakfast" else ""}.
% endif
% if has_dio_jtag_pads:
            A separate cover uses a high DIO pad input at the Pinmux boundary under JTAG override.
% endif
% if has_shared_i3c0 or has_secondary_i3c1:
            I3C covers reach both opposite-level combinations of SCL and SDA for each instance.
% endif

            [req-constant-and-pad-selections]: ../doc/fpv/requirements.md#constant-and-pad-selections
% if enable_strap_sampling:
            [req-terms-used-in-the-tap-select]: ../doc/fpv/requirements.md#terms-used-in-the-tap-selection-requirements
% endif
            [req-inputs-forced-to-zero]: ../doc/fpv/requirements.md#inputs-forced-to-zero
% if has_shared_i3c0 or has_secondary_i3c1:
            [req-shared-i3c-input-selection]: ../doc/fpv/requirements.md#shared-i3c-input-selection
% endif
            [req-dio-inputs]: ../doc/fpv/requirements.md#dio-inputs'''
      stage: V1
      priority: "1"
      tests: []
      features: [
        "REQ_IN_01",
        "REQ_IN_02",
        "REQ_IN_03a",
% if enable_strap_sampling:
        "REQ_IN_03b",
% endif
        "REQ_IN_04",
        "REQ_IN_05",
% if has_shared_i3c0:
        "REQ_IN_08a",
% endif
% if has_secondary_i3c1:
        "REQ_IN_08b",
% endif
% if has_dio_jtag_pads:
        "REQ_IN_09",
% endif
      ]
    }
<%\
sparse_inputs = any(0 < len(port["pads"]) < n_mio_pads for port in mio_periph_ins)
%>\
% if sparse_inputs:
    {
      name: sparse_input_routing
      desc: '''The check covers [disallowed pad selections][req-constant-and-pad-selections] while the receiving partition is powered and out of isolation.

            | Check and planned assertion                                                      | Kind    | Requirements                                  |
            | ---                                                                              | ---     | ---                                           |
            | Restricted pad selection returns 0: `assert_InPadRestrict_RestrictedPadReturns0` | forward | [REQ_IN_07][req-inputs-forced-to-zero] |

            A cover exercises a selection outside the input's allowed set.

            [req-constant-and-pad-selections]: ../doc/fpv/requirements.md#constant-and-pad-selections
            [req-inputs-forced-to-zero]: ../doc/fpv/requirements.md#inputs-forced-to-zero'''
      stage: V2
      priority: "2"
      tests: []
      features: ["REQ_IN_07"]
    }
% endif
<%\
from ipgen.pinmux_gen import PART_PRIMARY, PART_SECONDARY, mio_pad_muxed_in

# Three selector encodings come before the peripheral outputs.
outsel_count = n_mio_periph_out + 3
has_unused_outsel = outsel_count < (1 << (outsel_count - 1).bit_length())

pad_mux_in_primary = mio_pad_muxed_in(n_mio_pads, mio_periph_outs, PART_PRIMARY)
primary_pad_muxes = any(pad_mux_in_primary)
secondary_pad_muxes = any(mio_pad_muxed_in(n_mio_pads, mio_periph_outs, PART_SECONDARY))
has_forwarded_mio_output = any(
    pad_mux_in_primary[pad]
    for port in mio_periph_outs if port["partition"] == PART_SECONDARY
    for pad in (port["pads"] or range(n_mio_pads))
)

# The JTAG scope differs for DIO and the shared pad checks.
def normal_pad_routing(has_jtag):
    bypass = "[boundary scan bypass][req-boundary-scan-bypass]"
    if has_jtag and enable_boundary_scan_bypass:
        return f"neither the JTAG override nor {bypass} controls the pad"
    if has_jtag:
        return "the JTAG override does not control the pad"
    if enable_boundary_scan_bypass:
        return f"{bypass} does not control the pad"
    return ""

no_pad_override = normal_pad_routing(enable_strap_sampling)
no_dio_pad_override = normal_pad_routing(has_dio_jtag_pads)
%>\
    {
      name: output_select
      desc: '''**MIO routing**

            Under [normal routing][req-terms-used-in-the-output-sel], each MIO selection determines pad data and output enable.
            Covers reach constants, high-Z and allowed sources in ${"both partitions" if primary_pad_muxes and secondary_pad_muxes else "the secondary" if secondary_pad_muxes else "the primary"}.
% if has_forwarded_mio_output:
            They also reach a primary mux that selects a forwarded secondary output.
% endif
% if has_unused_outsel:
            A separate cover reaches an unused encoding.
% endif

            | Check and planned assertion                                                     | Kind    | Requirements                                                             |
            | ---                                                                             | ---     | ---                                                                      |
            | Constant 0 output: `assert_OutSel_Constant0Output`                              | forward | [REQ_OUT_01a1][req-mio-pad-outputs], [REQ_OUT_01a2][req-mio-pad-outputs] |
            | Constant 1 output: `assert_OutSel_Constant1Output`                              | forward | [REQ_OUT_01b1][req-mio-pad-outputs], [REQ_OUT_01b2][req-mio-pad-outputs] |
            | High-Z selection: `assert_OutSel_HighZSelection`                                | forward | [REQ_OUT_01c1][req-mio-pad-outputs], [REQ_OUT_01c2][req-mio-pad-outputs] |
            | Selected peripheral output drives the pad: `assert_OutSel_SelectedOutDrivesPad` | both    | [REQ_OUT_01d1][req-mio-pad-outputs], [REQ_OUT_01d2][req-mio-pad-outputs] |
% if has_unused_outsel:
            | Out-of-range selection is high-Z: `assert_OutSel_InvalidSelHighZ`               | forward | [REQ_OUT_01f1][req-mio-pad-outputs], [REQ_OUT_01f2][req-mio-pad-outputs] |
% endif

            **DIO routing**

            DIO routing applies to awake pads in powered, non-isolated partitions${" where " + no_dio_pad_override if no_dio_pad_override else ""}.

            | Check and planned assertion                                         | Kind | Requirements                                                           |
            | ---                                                                 | ---  | ---                                                                    |
            | DIO pad follows its peripheral: `assert_OutSel_DioPadFollowsPeriph` | both | [REQ_OUT_03a][req-dio-pad-outputs], [REQ_OUT_03b][req-dio-pad-outputs] |

% if enable_boundary_scan_bypass:
            [req-boundary-scan-bypass]: ../doc/fpv/requirements.md#boundary-scan-bypass-requirements
% endif
            [req-terms-used-in-the-output-sel]: ../doc/fpv/requirements.md#terms-used-in-the-output-selection-requirements
            [req-mio-pad-outputs]: ../doc/fpv/requirements.md#mio-pad-outputs
            [req-dio-pad-outputs]: ../doc/fpv/requirements.md#dio-pad-outputs'''
      stage: V1
      priority: "1"
      tests: []
      features: [
        "REQ_OUT_01a1",
        "REQ_OUT_01a2",
        "REQ_OUT_01b1",
        "REQ_OUT_01b2",
        "REQ_OUT_01c1",
        "REQ_OUT_01c2",
        "REQ_OUT_01d1",
        "REQ_OUT_01d2",
% if has_unused_outsel:
        "REQ_OUT_01f1",
        "REQ_OUT_01f2",
% endif
        "REQ_OUT_03a",
        "REQ_OUT_03b"
      ]
    }
<%\
restricted_output_routes = any(0 < len(port["pads"]) < n_mio_pads for port in mio_periph_outs)
%>\
% if restricted_output_routes:
    {
      name: output_pad_restriction
      desc: '''The checks cover restricted MIO output selections under [normal routing][req-terms-used-in-the-output-sel].

            | Check and planned assertion                                                                    | Kind    | Requirements                        |
            | ---                                                                                            | ---     | ---                                 |
            | Restricted output selection disables the pad: `assert_OutPadRestrict_RestrictedSelDisablesPad` | forward | [REQ_OUT_01e1][req-mio-pad-outputs] |
            | Restricted output selection zeroes the output: `assert_OutPadRestrict_RestrictedSelDrives0`    | forward | [REQ_OUT_01e2][req-mio-pad-outputs] |

            A cover exercises a restricted selection while the peripheral drives data 1 with output enable 1.

            [req-terms-used-in-the-output-sel]: ../doc/fpv/requirements.md#terms-used-in-the-output-selection-requirements
            [req-mio-pad-outputs]: ../doc/fpv/requirements.md#mio-pad-outputs'''
      stage: V2
      priority: "2"
      tests: []
      features: ["REQ_OUT_01e1", "REQ_OUT_01e2"]
    }
% endif
    {
      name: sleep_retention
      desc: '''**Sleep status**

            The checks cover [status bit][req-terms-used-in-the-sleep-rete] updates at enabled sleep entry and software clears that take priority.

            | Check and planned assertion                                             | Kind     | Requirements                                                                   |
            | ---                                                                     | ---      | ---                                                                            |
            | Status bit set at sleep entry: `assert_Sleep_StatusSetAtEntry`          | forward  | [REQ_SLP_01][req-setting-the-status-bit]                                       |
            | Status bit set only at sleep entry: `assert_Sleep_StatusSetOnlyAtEntry` | backward | [REQ_SLP_02][req-setting-the-status-bit]                                       |
            | Status bit held until cleared: `assert_Sleep_StatusHeldUntilCleared`    | stable   | [REQ_SLP_05a][req-clearing-the-status-bit]                                     |
            | Status bit cleared by software: `assert_Sleep_SoftwareClearsStatus`     | forward  | [REQ_SLP_05b][req-clearing-the-status-bit]                                     |
            | Software clear wins over sleep entry: `assert_Sleep_ClearWinsOverEntry` | forward  | [REQ_SLP_06][req-clearing-the-status-bit], [REQ_REG_01b4][req-register-fields] |

% for kind, count in (("MIO", n_mio_pads), ("DIO", n_dio_pads)):
    % if count > 32:
<% boundaries = " and ".join(f"`{index - 1}`/`{index}`" for index in range(32, count, 32)) %>\
            Covers start with both bits set at each ${kind} status register bank boundary (${boundaries}) and clear each bit separately.

    % endif
% endfor
            **Retained outputs**

            Retained outputs follow the mode selected at sleep entry while the status bit is set${" and " + no_pad_override if no_pad_override else ""}.
% if enable_strap_sampling or enable_boundary_scan_bypass:
            In `Keep` mode, the primary captures data and output enable before pad overrides.
% endif

            | Check and planned assertion                                     | Kind    | Requirements                                                                         |
            | ---                                                             | ---     | ---                                                                                  |
            | Constant 0 output in sleep: `assert_Sleep_Constant0WhileAsleep` | forward | [REQ_SLP_03a1][req-output-while-retained], [REQ_SLP_03a2][req-output-while-retained] |
            | Constant 1 output in sleep: `assert_Sleep_Constant1WhileAsleep` | forward | [REQ_SLP_03b1][req-output-while-retained], [REQ_SLP_03b2][req-output-while-retained] |
            | High-Z output in sleep: `assert_Sleep_HighZWhileAsleep`         | forward | [REQ_SLP_03c1][req-output-while-retained]                                            |
            | High-Z output data is 0 in sleep: `assert_Sleep_HighZDataZero`  | forward | [REQ_SLP_03c2][req-output-while-retained]                                            |
            | Kept output in sleep: `assert_Sleep_KeptOutWhileAsleep`         | stable  | [REQ_SLP_03d1][req-output-while-retained], [REQ_SLP_03d2][req-output-while-retained] |

            **Recapture and release**

            Each enabled sleep entry recaptures the output.
            It stays in effect until another enabled entry, software clear, or primary reset.
            A cover changes the mode between entries while the status bit stays set.

            | Check and planned assertion | Kind | Requirements |
            | --- | --- | --- |
            | A mode write leaves retained output enable unchanged until the cycle after the next enabled sleep entry: `assert_Sleep_AsleepEnableIgnoresModeWrite` | stable | [REQ_SLP_07a][req-sleep-mode-writes-while-reta] |
            | A mode write leaves retained output data unchanged until the cycle after the next enabled sleep entry: `assert_Sleep_AsleepDataIgnoresModeWrite` | stable | [REQ_SLP_07b][req-sleep-mode-writes-while-reta] |

% if enable_boundary_scan_bypass:
            [req-boundary-scan-bypass]: ../doc/fpv/requirements.md#boundary-scan-bypass-requirements
% endif
            [req-terms-used-in-the-sleep-rete]: ../doc/fpv/requirements.md#terms-used-in-the-sleep-retention-requirements
            [req-setting-the-status-bit]: ../doc/fpv/requirements.md#setting-the-status-bit
            [req-clearing-the-status-bit]: ../doc/fpv/requirements.md#clearing-the-status-bit
            [req-register-fields]: ../doc/fpv/requirements.md#register-fields
            [req-output-while-retained]: ../doc/fpv/requirements.md#output-while-retained
            [req-sleep-mode-writes-while-reta]: ../doc/fpv/requirements.md#sleep-mode-writes-while-retained'''
      stage: V2
      priority: "2"
      tests: []
      features: [
        "REQ_SLP_01",
        "REQ_SLP_02",
        "REQ_SLP_03a1",
        "REQ_SLP_03a2",
        "REQ_SLP_03b1",
        "REQ_SLP_03b2",
        "REQ_SLP_03c1",
        "REQ_SLP_03c2",
        "REQ_SLP_03d1",
        "REQ_SLP_03d2",
        "REQ_SLP_05a",
        "REQ_SLP_05b",
        "REQ_SLP_06",
        "REQ_SLP_07a",
        "REQ_SLP_07b",
        "REQ_REG_01b4"
      ]
    }
    {
      name: pad_attr
      desc: '''**Attribute outputs**

            Pad attribute outputs match read-back${" while " + no_pad_override if no_pad_override else ""}.

            | Check and planned assertion | Kind | Requirements |
            | --- | --- | --- |
            | Attribute output matches the read-back: `assert_PadAttr_OutMatchesReadback` | both | [REQ_ATTR_01a][req-attribute-outputs], [REQ_ATTR_01b][req-attribute-outputs], [REQ_ATTR_01c][req-attribute-outputs], [REQ_ATTR_01d][req-attribute-outputs], [REQ_ATTR_01e][req-attribute-outputs], [REQ_ATTR_01f][req-attribute-outputs], [REQ_ATTR_01g][req-attribute-outputs], [REQ_ATTR_01h][req-attribute-outputs], [REQ_ATTR_01i][req-attribute-outputs], [REQ_ATTR_01j][req-attribute-outputs], [REQ_ATTR_02a][req-attribute-outputs], [REQ_ATTR_02b][req-attribute-outputs], [REQ_ATTR_02c][req-attribute-outputs], [REQ_ATTR_02d][req-attribute-outputs], [REQ_ATTR_02e][req-attribute-outputs], [REQ_ATTR_02f][req-attribute-outputs], [REQ_ATTR_02g][req-attribute-outputs], [REQ_ATTR_02h][req-attribute-outputs], [REQ_ATTR_02i][req-attribute-outputs], [REQ_ATTR_02j][req-attribute-outputs] |
            | Supported output bits match the configured reset value through the first accepted write${" while " + no_pad_override if no_pad_override else ""}: `assert_PadAttr_PostResetOutSupported` | stable | [REQ_ATTR_04a][req-reset-value] |
            | Unsupported output bits are 0 through the first accepted write${" while " + no_pad_override if no_pad_override else ""}: `assert_PadAttr_PostResetOutUnsupported` | stable | [REQ_ATTR_04b][req-reset-value] |

            **Register read-back**

            The read-back checks apply to successful reads from reset onward.

            | Check and planned assertion                                                                                                          | Kind  | Requirements                  |
            | ---                                                                                                                                  | ---   | ---                           |
            | Supported bits read back their configured reset values through the first accepted write: `assert_PadAttr_ResetReadbackMatchesConfig` | both  | [REQ_ATTR_03b][req-read-back] |
            | After the post-reset period, supported bits read back the last accepted write: `assert_PadAttr_ReadBackLastWrite`                    | both  | [REQ_ATTR_03b][req-read-back] |
            | Unsupported attribute bits read back 0: `assert_PadAttr_UnsupportedBitsRead0`                                                        | legal | [REQ_ATTR_03a][req-read-back] |

% if enable_boundary_scan_bypass:
            [req-boundary-scan-bypass]: ../doc/fpv/requirements.md#boundary-scan-bypass-requirements
% endif
            [req-attribute-outputs]: ../doc/fpv/requirements.md#attribute-outputs
            [req-read-back]: ../doc/fpv/requirements.md#read-back
            [req-reset-value]: ../doc/fpv/requirements.md#reset-value'''
      stage: V2
      priority: "2"
      tests: []
      features: [
        "REQ_ATTR_01a",
        "REQ_ATTR_01b",
        "REQ_ATTR_01c",
        "REQ_ATTR_01d",
        "REQ_ATTR_01e",
        "REQ_ATTR_01f",
        "REQ_ATTR_01g",
        "REQ_ATTR_01h",
        "REQ_ATTR_01i",
        "REQ_ATTR_01j",
        "REQ_ATTR_02a",
        "REQ_ATTR_02b",
        "REQ_ATTR_02c",
        "REQ_ATTR_02d",
        "REQ_ATTR_02e",
        "REQ_ATTR_02f",
        "REQ_ATTR_02g",
        "REQ_ATTR_02h",
        "REQ_ATTR_02i",
        "REQ_ATTR_02j",
        "REQ_ATTR_03a",
        "REQ_ATTR_03b",
        "REQ_ATTR_04a",
        "REQ_ATTR_04b"
      ]
    }
    {
      name: regwen
      desc: '''Locked read-back stays constant until primary reset.
            Pad attribute outputs also hold their locked value${" while " + no_pad_override if no_pad_override else ""}.

            | Check and planned assertion                                                | Kind   | Requirements                              |
            | ---                                                                        | ---    | ---                                       |
            | Attribute output held while locked: `assert_Regwen_AttrOutHeldWhileLocked` | stable | [REQ_LOCK_03a][req-locked-down-registers] |
            | Read-back held while locked: `assert_Regwen_ReadbackHeldWhileLocked`       | stable | [REQ_LOCK_03b][req-locked-down-registers] |

% if enable_boundary_scan_bypass:
            [req-boundary-scan-bypass]: ../doc/fpv/requirements.md#boundary-scan-bypass-requirements
% endif
            [req-locked-down-registers]: ../doc/fpv/requirements.md#locked-down-registers'''
      stage: V2
      priority: "2"
      tests: []
      features: ["REQ_LOCK_03a", "REQ_LOCK_03b"]
    }
    {
      name: tlul_bus
      desc: '''**Response matching and timing**

            With one request outstanding, the checks match the response to the accepted request.
            Timing runs from request acceptance to first response presentation, even under backpressure.

            | Check and planned assertion                                                                        | Kind     | Requirements                       |
            | ---                                                                                                | ---      | ---                                |
            | Each completed A-channel handshake gets a response: `assert_TlulBus_ResponseForRequest`            | forward  | [REQ_BUS_01a][req-tl-ul-responses] |
            | Each completed A-channel handshake gets at most one response: `assert_TlulBus_NoDuplicateResponse` | backward | [REQ_BUS_01a][req-tl-ul-responses] |
            | Every response to a completed request follows the TL-UL device rules: `assert_TlulBus_DeviceRules` | legal    | [REQ_BUS_01c][req-tl-ul-responses] |
            | Every response carries its request's source ID: `assert_TlulBus_ResponseSourceMatchesRequest`      | both     | [REQ_BUS_01d][req-tl-ul-responses] |

            **Error responses and byte masks**

            The checks cover [failed requests][req-terms-used-in-the-register-b] and [specified error conditions][req-error-conditions].
            A rejected write can still coincide with a hardware update to a cause or sleep status bit.

            Covers distinguish a malformed mask from a valid partial write with a noncontiguous mask that enables all required bytes.

            | Check and planned assertion                                                                                            | Kind     | Requirements                                   |
            | ---                                                                                                                    | ---      | ---                                            |
            | Every error response matches a failed request or a listed error condition: `assert_TlulBus_ErrorOnlyForErrorCondition` | backward | [REQ_BUS_02a][req-tl-ul-responses]             |
            | A noncontiguous `PutPartialData` succeeds if the mask covers every required byte lane, integrity checks pass, and no [specified error condition][req-error-conditions] applies: `assert_TlulBus_MaskNoncontiguityAloneNoError` | forward | [REQ_BUS_02b][req-tl-ul-responses] |
            | Error response to a failed request: `assert_TlulBus_ErrRspToFailedReq`                                                 | forward  | [REQ_BUS_04][req-tl-ul-responses]              |
            | Failed write causes no software update: `assert_TlulBus_FailedWriteNoSoftwareUpdate`                                   | forward  | [REQ_BUS_05][req-tl-ul-responses]              |
            | No software update on a write with an error: `assert_TlulBus_ErrorWriteNoUpdate`                                       | forward  | [REQ_BUS_11][req-writes-with-an-error-respons] |
            | Write with an error response causes no software update (through other checks)                                          | forward  | [REQ_BUS_11][req-writes-with-an-error-respons] |

            **Address decoding and integrity**

            The checks cover register decoding and response integrity.

            | Check and planned assertion                                                                                     | Kind | Requirements                        |
            | ---                                                                                                             | ---  | ---                                 |
            | Register word selection depends only on address bits [`BlockAw` &#8722; 1:2]: `assert_TlulBus_LowAddressDecode` | both | [REQ_BUS_10g][req-error-conditions] |
            | Response opcode, size and error use the TL-UL response integrity code: `assert_TlulBus_CorrectRspIntg`          | both | [REQ_BUS_03a][req-tl-ul-responses]  |
            | Response data uses the TL-UL data integrity code: `assert_TlulBus_CorrectRspDataIntg`                           | both | [REQ_BUS_03b][req-tl-ul-responses]  |

            [req-terms-used-in-the-register-b]: ../doc/fpv/requirements.md#terms-used-in-the-register-block-and-bus-requirements
            [req-error-conditions]: ../doc/fpv/requirements.md#error-conditions
            [req-tl-ul-responses]: ../doc/fpv/requirements.md#tl-ul-responses
            [req-writes-with-an-error-respons]: ../doc/fpv/requirements.md#writes-with-an-error-response'''
      stage: V2
      priority: "2"
      tests: []
      features: [
        "REQ_BUS_01a",
        "REQ_BUS_01c",
        "REQ_BUS_01d",
        "REQ_BUS_02a",
        "REQ_BUS_02b",
        "REQ_BUS_03a",
        "REQ_BUS_03b",
        "REQ_BUS_04",
        "REQ_BUS_05",
        "REQ_BUS_11",
        "REQ_BUS_10g"
      ]
    }
    {
      name: alert
      desc: '''**Fatal alerts**

            The fatal alert checks include failed requests that never reach acceptance, alerts repeated until reset, and the write-enable error path.
            The handshake checks apply at the Pinmux interface.
            See the [alert receiver conditions][environment-assumptions].
% if topname == "englishbreakfast":
            English Breakfast ties the alert receiver input idle at chip level.
% endif
            A cover targets a completed alert handshake before the failed request is accepted, with an earlier response for a different source ID stalled.

            | Check and planned assertion                                                                  | Kind      | Requirements                   |
            | ---                                                                                          | ---       | ---                            |
            | Fatal alert within the bound from the failed request's first `a_valid` cycle, regardless of `a_ready`: `assert_Alert_FatalOnFailedReq` | forward | [REQ_BUS_06a][req-fatal-alert] |
            | Fatal alert repeated until reset: `assert_Alert_FatalRepeatedUntilReset`                     | forward   | [REQ_BUS_06b][req-fatal-alert] |
            | Write-enable one-hot error reaches the fatal alert input: `check_Alert_RegWeErrReachesFatal` | structure | [REQ_BUS_09][req-fatal-alert]  |

            **Alert tests**

            The checks cover tests received while the sender is idle.
            The alert test lock starts open after reset and closes on an accepted clear.

            | Check and planned assertion                                                           | Kind     | Requirements                                                  |
            | ---                                                                                   | ---      | ---                                                           |
            | Alert event after an alert test: `assert_Alert_EventAfterAlertTest`                   | forward  | [REQ_BUS_07a1][req-fatal-alert]                               |
            | No spurious alert event: `assert_Alert_NoSpuriousEvent`                               | backward | [REQ_BUS_07b][req-fatal-alert], [REQ_BUS_09][req-fatal-alert] |
            | Test alert events do not outnumber tests: `assert_Alert_TestEventsBounded`            | backward | [REQ_BUS_07a2][req-fatal-alert]                               |
            | Alert-test lock stays closed after a write of 1: `assert_Alert_TestRegwenStaysClosed` | stable   | [REQ_BUS_07b][req-fatal-alert]                                |
            | Disabled alert testing produces no test event: `assert_Alert_NoEventWhenTestDisabled` | forward  | [REQ_BUS_07b][req-fatal-alert]                                |

            **Ping responses**

            Out of reset, the ping check allows a new or pending fatal alert or alert test to take priority until the next handshake starts or the response deadline passes, whichever comes first.

            | Check and planned assertion                                                                             | Kind     | Requirements                  |
            | ---                                                                                                     | ---      | ---                           |
            | An eligible ping gets a completed alert handshake within the bound: `assert_Alert_EventAfterPing`       | forward  | [REQ_BUS_08][req-fatal-alert] |
            | An eligible ping accounts for at most one completed alert handshake: `assert_Alert_PingEventAtMostOnce` | backward | [REQ_BUS_08][req-fatal-alert] |

            [environment-assumptions]: ../doc/fpv/#environment-assumptions
            [req-fatal-alert]: ../doc/fpv/requirements.md#fatal-alert'''
      stage: V2S
      priority: "2"
      tests: []
      features: [
        "REQ_BUS_06a",
        "REQ_BUS_06b",
        "REQ_BUS_07a1",
        "REQ_BUS_07a2",
        "REQ_BUS_07b",
        "REQ_BUS_08",
        "REQ_BUS_09"
      ]
    }
<%\
restricted_wakeup_pads = not (all(mio_pad_wakeup) and all(dio_pad_wakeup))
# Chip wrappers assign SPI_DEV_CLK to these banks.
scan_clock_bank = {"earlgrey": "MIO", "englishbreakfast": "DIO"}.get(topname)
has_scan_clock_target = scan_clock_bank is not None
mio_scan_clock_can_wake = scan_clock_bank == "MIO" and any(
    pad == "SPI_DEV_CLK" and enabled
    for (pad, _), enabled in zip(mio_pad_attr_resvals, mio_pad_wakeup)
)
dio_scan_clock_can_wake = scan_clock_bank == "DIO" and any(
    pad == "SPI_DEV_CLK" and enabled
    for (pad, _), enabled in zip(dio_pad_attr_resvals, dio_pad_wakeup)
)
scan_clock_can_wake = mio_scan_clock_can_wake or dio_scan_clock_can_wake
scan_clock_masked_by_wakeup_list = has_scan_clock_target and not scan_clock_can_wake
watched_signal_ids = ["REQ_WKUP_01a", "REQ_WKUP_01b"]
if enable_strap_sampling:
    watched_signal_ids.append("REQ_WKUP_01c")
watched_signal_ids.extend(["REQ_WKUP_02", "REQ_WKUP_03"])
if restricted_wakeup_pads:
    watched_signal_ids.append("REQ_WKUP_21")
if has_scan_clock_target:
    watched_signal_ids.append("REQ_WKUP_23")
%>\
    {
      name: wakeup_detect
      desc: '''**Watched input**

            The detector input follows the AON pad-type selection, unsynchronized pad index and top's wakeup list.
            Constant selections retain their values.
            An out-of-range index${" or a pad outside the list" if restricted_wakeup_pads else ""} gives zero.
% if enable_strap_sampling:
            TAP ownership leaves the watched input unchanged.
% endif
% if has_scan_clock_target:

            Scan mode masks the selected scan clock pad.
% endif
% if scan_clock_masked_by_wakeup_list:
            The wakeup list already masks that pad, so a separate check observes the scan gate before the list mask.
% endif
% if topname == "englishbreakfast":
            The Verilator IP configuration exposes the DIO scan clock for this check.
            At chip level the AST keeps scan mode off, and CW305 gives the pad no scan role.
% endif

            | Check and planned assertion | Kind | Requirements |
            | --- | --- | --- |
            | Watched signal matches its selection: `assert_WkupDetect_WatchedMatchesSel` | both | ${", ".join(f"[{req}][req-the-watched-signal]" for req in watched_signal_ids)} |
% if scan_clock_masked_by_wakeup_list:
            | Scan gate masks only in scan mode before the list mask: `assert_WkupDetect_ScanGateMatchesMode` | both | [REQ_WKUP_23][req-the-watched-signal] |
% endif

            **Filter state and output**

            The checks cover reset and sampling from reset release.
            Watched-input comparisons allow for [filter startup][filter-startup].

            | Check and planned assertion | Kind | Requirements |
            | --- | --- | --- |
            | Bypassed filter forwards the delayed watched signal after startup: `assert_WkupDetect_BypassFollowsSynchronizer` | both | [REQ_WKUP_04][req-the-forwarded-value] |
            | Turning on FILTER forwards the stored filter value: `assert_WkupDetect_FilterEnableSelectsStoredValue` | forward | [REQ_WKUP_05a][req-the-forwarded-value] |
            | Four equal samples update the forwarded value while FILTER stays on: `assert_WkupDetect_FwdUpdatesOn4EqualSamples` | forward | [REQ_WKUP_05b][req-the-forwarded-value] |
            | With FILTER on, the forwarded value holds until four samples agree on a new value: `assert_WkupDetect_FwdHoldsUntil4Agree` | stable | [REQ_WKUP_05b][req-the-forwarded-value] |
            | Four equal samples update the stored filter value: `assert_WkupDetect_FourSamplesUpdateStoredFilter` | forward | [REQ_WKUP_05d][req-the-forwarded-value] |
            | AON reset clears the detector's stored filter value: `assert_WkupDetect_AonResetClearsFilter` | forward | [REQ_WKUP_05d][req-the-forwarded-value] |
            | An enabled detector feeds its pattern matcher from the filter when the AON copy of `FILTER` is on and from the two-flop synchronizer when it is off: `assert_WkupDetect_FwdValueMatchesModel` | both | [REQ_WKUP_13a][req-the-forwarded-value] |
            | Synchronizer samples every AON cycle outside reset: `assert_WkupDetect_SyncSamplesWhileDisabled` | forward | [REQ_WKUP_13b][req-the-forwarded-value] |
            | Filter samples every AON cycle outside reset: `assert_WkupDetect_FilterSamplesWhileDisabled` | forward | [REQ_WKUP_13b][req-the-forwarded-value] |
            | Outside AON reset, the prior-sample register captures the forwarded value on every AON rising edge: `assert_WkupDetect_StoresForwardedValue` | forward | [REQ_WKUP_13c][req-the-forwarded-value] |
            | If AON reset stays deasserted across a disabled-to-enabled transition, edge detection uses the sample from the last disabled cycle: `assert_WkupDetect_EdgeUsesLastDisabledSample` | both | [REQ_WKUP_13c][req-the-forwarded-value] |

            A cover changes the forwarded value while the detector is disabled and observes the change in the prior-sample register.
            Another cover exercises a qualifying edge on the first enabled cycle with AON reset deasserted.

            **Detection modes**

            The checks cover edge-triggered writes from enabled detectors, including the fallback for undefined modes.

            | Check and planned assertion                                                                               | Kind     | Requirements                      |
            | ---                                                                                                       | ---      | ---                               |
            | A rising edge requests a write in Posedge mode: `assert_WkupDetect_PosedgeSetsCause`                      | forward  | [REQ_WKUP_06][req-the-edge-modes] |
            | A cause-bit write in Posedge mode requires its programmed edge: `assert_WkupDetect_PosedgeWriteNeedsEdge` | backward | [REQ_WKUP_06][req-the-edge-modes] |
            | At most one cause-bit write per Posedge detection: `assert_WkupDetect_PosedgeWritesAtMostOnce`            | backward | [REQ_WKUP_06][req-the-edge-modes] |
            | A falling edge requests a write in Negedge mode: `assert_WkupDetect_NegedgeSetsCause`                     | forward  | [REQ_WKUP_07][req-the-edge-modes] |
            | A cause-bit write in Negedge mode requires its programmed edge: `assert_WkupDetect_NegedgeWriteNeedsEdge` | backward | [REQ_WKUP_07][req-the-edge-modes] |
            | At most one cause-bit write per Negedge detection: `assert_WkupDetect_NegedgeWritesAtMostOnce`            | backward | [REQ_WKUP_07][req-the-edge-modes] |
            | Either edge requests a write in Edge mode: `assert_WkupDetect_EdgeSetsCause`                              | forward  | [REQ_WKUP_08][req-the-edge-modes] |
            | A cause-bit write in Edge mode requires its programmed edge: `assert_WkupDetect_EdgeWriteNeedsEdge`       | backward | [REQ_WKUP_08][req-the-edge-modes] |
            | At most one cause-bit write per Edge detection: `assert_WkupDetect_EdgeWritesAtMostOnce`                  | backward | [REQ_WKUP_08][req-the-edge-modes] |
            | An undefined mode uses Posedge detection: `assert_WkupDetect_UndefinedModeUsesPosedge`                    | both     | [REQ_WKUP_11][req-the-edge-modes] |
            | A disabled detector makes no cause-bit write: `assert_WkupDetect_DisabledDoesNotWriteCause`               | backward | [REQ_WKUP_12][req-the-enable]     |

            **Timed modes**

            With a positive threshold, timed writes occur in the cycle after the count completes if the detector stays enabled and AON reset stays deasserted through the write edge.

            | Check and planned assertion                                                                                                | Kind     | Requirements                        |
            | ---                                                                                                                        | ---      | ---                                 |
            | A completed TimedHigh count requests a write even if the forwarded value changes in the write cycle: `assert_WkupDetect_TimedHighSetsCause` | forward | [REQ_WKUP_09a][req-the-timed-modes] |
            | A cause-bit write in TimedHigh mode requires a completed count: `assert_WkupDetect_TimedHighWriteNeedsCount`               | backward | [REQ_WKUP_09a][req-the-timed-modes] |
            | At most one cause-bit write per completed TimedHigh count: `assert_WkupDetect_TimedHighWritesAtMostOnce`                   | backward | [REQ_WKUP_09a][req-the-timed-modes] |
            | TimedHigh count restarts at 0 after the write cycle: `assert_WkupDetect_TimedHighRestartsCount` | forward | [REQ_WKUP_09d][req-the-timed-modes] |
            | A completed TimedLow count requests a write even if the forwarded value changes in the write cycle: `assert_WkupDetect_TimedLowSetsCause` | forward | [REQ_WKUP_10a][req-the-timed-modes] |
            | A cause-bit write in TimedLow mode requires a completed count: `assert_WkupDetect_TimedLowWriteNeedsCount`                 | backward | [REQ_WKUP_10a][req-the-timed-modes] |
            | At most one cause-bit write per completed TimedLow count: `assert_WkupDetect_TimedLowWritesAtMostOnce`                     | backward | [REQ_WKUP_10a][req-the-timed-modes] |
            | TimedLow count restarts at 0 after the write cycle: `assert_WkupDetect_TimedLowRestartsCount` | forward | [REQ_WKUP_10d][req-the-timed-modes] |
            | With threshold 0, a timed mode requests a write every enabled cycle: `assert_WkupDetect_ZeroThWritesEachTimedCycle` | forward  | [REQ_WKUP_22][req-the-timed-modes]  |

            **Cause-bit writes**

            | Check and planned assertion                                                                                      | Kind     | Requirements                     |
            | ---                                                                                                              | ---      | ---                              |
            | Hardware write sets the cause bit unless software clears it on the same edge: `assert_WkupDetect_WriteSetsCause` | forward  | [REQ_WKUP_14][req-the-cause-bit] |
            | Cause bit rises only after a hardware write: `assert_WkupDetect_CauseSetOnlyAfterWrite`                          | backward | [REQ_WKUP_14][req-the-cause-bit] |
% if restricted_wakeup_pads:

            **Masked input cases**

            A cover targets a falling edge when the wakeup list forces the input low.
            The same low input qualifies for timed low detection at a positive threshold.
    % if all(dio_pad_wakeup):
            The cover uses an MIO pad because all DIO pads are wakeup-capable.
    % endif
% endif

            [filter-startup]: ../doc/fpv/#checker-timing
            [req-the-edge-modes]: ../doc/fpv/requirements.md#the-edge-modes
            [req-the-timed-modes]: ../doc/fpv/requirements.md#the-timed-modes
            [req-the-enable]: ../doc/fpv/requirements.md#the-enable
            [req-the-cause-bit]: ../doc/fpv/requirements.md#the-cause-bit
            [req-the-watched-signal]: ../doc/fpv/requirements.md#the-watched-signal
            [req-the-forwarded-value]: ../doc/fpv/requirements.md#the-forwarded-value'''
      stage: V2
      priority: "1"
      tests: []
      features: [
        "REQ_WKUP_06",
        "REQ_WKUP_07",
        "REQ_WKUP_08",
        "REQ_WKUP_09a",
        "REQ_WKUP_09d",
        "REQ_WKUP_10a",
        "REQ_WKUP_10d",
        "REQ_WKUP_11",
        "REQ_WKUP_22",
        "REQ_WKUP_12",
        "REQ_WKUP_14",
% for req in watched_signal_ids:
        "${req}",
% endfor
        "REQ_WKUP_04",
        "REQ_WKUP_05a",
        "REQ_WKUP_05b",
        "REQ_WKUP_05d",
        "REQ_WKUP_13a",
        "REQ_WKUP_13b",
        "REQ_WKUP_13c"
      ]
    }
    {
      name: wakeup_cause
      desc: '''**Cause-bit updates**

            Cause-bit checks cover hardware sets, software clears and AON reset, including coincident writes.

            | Check and planned assertion                                                                                       | Kind    | Requirements                        |
            | ---                                                                                                               | ---     | ---                                 |
            | Hardware only sets the cause bit: `assert_WkupCause_HardwareOnlySetsCause`                                        | stable  | [REQ_WKUP_16a][req-the-cause-bit]   |
            | The cause bit stays set until cleared: `assert_WkupCause_HeldUntilCleared`                                        | stable  | [REQ_WKUP_16a][req-the-cause-bit]   |
            | Software clear wins over a hardware write: `assert_WkupCause_ClearWinsOverWrite`                                  | forward | [REQ_WKUP_17][req-the-cause-bit]    |
            | Writes that reach the same cause bit on the same AON edge follow field priority: `assert_WkupCause_WritePriority` | forward | [REQ_REG_01b4][req-register-fields] |
            | AON reset clears the cause bits: `assert_WkupCause_AonResetClears`                                                | forward | [REQ_WKUP_16b2][req-the-cause-bit]  |

            **Wakeup request**

            The wakeup request reflects whether any cause bit is set.

            | Check and planned assertion                                                                          | Kind     | Requirements                          |
            | ---                                                                                                  | ---      | ---                                   |
            | A set cause bit keeps the wakeup request high: `assert_WkupCause_ReqWhileCauseSet`                   | forward  | [REQ_WKUP_18][req-the-wakeup-request] |
            | The wakeup request stays low when all cause bits are clear: `assert_WkupCause_NoReqWhileCausesClear` | backward | [REQ_WKUP_18][req-the-wakeup-request] |

            [req-register-fields]: ../doc/fpv/requirements.md#register-fields
            [req-the-cause-bit]: ../doc/fpv/requirements.md#the-cause-bit
            [req-the-wakeup-request]: ../doc/fpv/requirements.md#the-wakeup-request'''
      stage: V2
      priority: "2"
      tests: []
      features: ["REQ_WKUP_16a", "REQ_WKUP_17", "REQ_REG_01b4", "REQ_WKUP_16b2", "REQ_WKUP_18"]
    }
    {
      name: wakeup_sync
      desc: '''**AON write transfer**

            Accepted writes to synchronized detector registers and cause clears must reach AON within the AON-cycle bound while both clocks run and both resets stay deasserted.
            The bound includes any wait for a pending hardware update.

            | Check and planned assertion                                                                                                 | Kind     | Requirements                        |
            | ---                                                                                                                         | ---      | ---                                 |
            | Enable write reaches its AON copy within the response bound: `assert_WkupSync_EnableWriteReachesAonCopy`                    | forward  | [REQ_WKUP_19a1][req-the-aon-copies] |
            | Enable AON copy changes only after a write or reset: `assert_WkupSync_EnableAonCopyNeedsWrite`                              | backward | [REQ_WKUP_19a2][req-the-aon-copies] |
            | Config write reaches its AON copy within the response bound: `assert_WkupSync_ConfigWriteReachesAonCopy`                    | forward  | [REQ_WKUP_19a1][req-the-aon-copies] |
            | Config AON copy changes only after a write or reset: `assert_WkupSync_ConfigAonCopyNeedsWrite`                              | backward | [REQ_WKUP_19a2][req-the-aon-copies] |
            | Threshold write reaches its AON copy within the response bound: `assert_WkupSync_ThresholdWriteReachesAonCopy`              | forward  | [REQ_WKUP_19a1][req-the-aon-copies] |
            | Threshold AON copy changes only after a write or reset: `assert_WkupSync_ThresholdAonCopyNeedsWrite`                        | backward | [REQ_WKUP_19a2][req-the-aon-copies] |
            | Write reaches the AON copy: `assert_WkupSync_WriteReachesAonCopy`                                                           | forward  | [REQ_REG_01b2][req-register-fields] |
            | AON copy takes the written value according to field access and hardware-write priority: `assert_WkupSync_AonCopyTakesWrite` | forward  | [REQ_REG_01b3][req-register-fields] |
            | Cause clear reaches the AON copy within the response bound: `assert_WkupSync_ClearReachesAonCopy`                           | forward  | [REQ_WKUP_19b1][req-the-aon-copies] |
            | No cause clear from the main clock domain without a software clear: `assert_WkupSync_NoClearWithoutWrite`                   | backward | [REQ_WKUP_19b2][req-the-aon-copies] |
            | The cause bit clears when a software clear reaches AON: `assert_WkupSync_ClearZeroesCause`                                  | forward  | [REQ_WKUP_16b1][req-the-cause-bit]  |

            **Write ordering**

            The ordering checks apply only to synchronized registers, so they exclude the pad selector.

            | Check and planned assertion                                                                                          | Kind    | Requirements                      |
            | ---                                                                                                                  | ---     | ---                               |
            | The configuration write reaches AON by the time the enable write arrives: `assert_WkupSync_ConfigReachesAonByEnable` | forward | [REQ_WKUP_20][req-the-aon-copies] |
            | The threshold write reaches AON by the time the enable write arrives: `assert_WkupSync_ThresholdReachesAonByEnable`  | forward | [REQ_WKUP_20][req-the-aon-copies] |

            **Access while a write is pending**

            A later access to the same register waits for the pending write to complete in AON.
            A cause read during a pending clear exercises this case.

            [req-register-fields]: ../doc/fpv/requirements.md#register-fields
            [req-the-cause-bit]: ../doc/fpv/requirements.md#the-cause-bit
            [req-the-aon-copies]: ../doc/fpv/requirements.md#the-aon-copies'''
      stage: V2
      priority: "2"
      tests: []
      features: [
        "REQ_WKUP_19a1",
        "REQ_WKUP_19a2",
        "REQ_WKUP_20",
        "REQ_REG_01b2",
        "REQ_REG_01b3",
        "REQ_WKUP_19b1",
        "REQ_WKUP_19b2",
        "REQ_WKUP_16b1"
      ]
    }
% if enable_usb_wakeup:
<%\
usb_sense_port = next((port for port in mio_periph_ins if port["name"] == "usbdev_sense"), None)
shared_usb_sense = usb_sense_port is not None and usb_sense_port["partition"] == "both"
usb_sense_uses_zero_default = (usb_sense_port is not None and "default_pad" not in usb_sense_port
                               and "default_const" not in usb_sense_port)
usb_sense_reset_source = "constant 0" if usb_sense_uses_zero_default else "the configured reset source"
usb_sense_reset_check = "ResetUsesZero" if usb_sense_uses_zero_default else "ResetUsesDefault"
%>\
    {
      name: usb_wakeup_ports
      desc: '''**Module connections**

            The checks trace the wakeup module's [connections][req-module-ports].
    % if topname == "englishbreakfast":
            The bus-not-idle check ends at the Pinmux output because English Breakfast ties the corresponding USB input low.
    % endif

            | Check and planned assertion                                                      | Kind      | Requirements                   |
            | ---                                                                              | ---       | ---                            |
            | D+ pull-up enable input: `assert_UsbWkupPorts_DpPullupEnIn`                      | both      | [REQ_USB_01][req-connections]  |
            | D- pull-up enable input: `assert_UsbWkupPorts_DnPullupEnIn`                      | both      | [REQ_USB_01][req-connections]  |
            | Suspend request input: `assert_UsbWkupPorts_SuspendReqIn`                        | both      | [REQ_USB_01][req-connections]  |
            | Wake acknowledge input: `assert_UsbWkupPorts_WakeAckIn`                          | both      | [REQ_USB_01][req-connections]  |
            | D+ pull-up enable output: `assert_UsbWkupPorts_DpPullupEnOut`                    | both      | [REQ_USB_02][req-connections]  |
            | D- pull-up enable output: `assert_UsbWkupPorts_DnPullupEnOut`                    | both      | [REQ_USB_02][req-connections]  |
            | Bus-not-idle event output: `assert_UsbWkupPorts_BusNotIdleOut`                   | both      | [REQ_USB_02][req-connections]  |
            | Bus reset event output: `assert_UsbWkupPorts_BusResetOut`                        | both      | [REQ_USB_02][req-connections]  |
            | Sense-lost event output: `assert_UsbWkupPorts_SenseLostOut`                      | both      | [REQ_USB_02][req-connections]  |
            | Active state output: `assert_UsbWkupPorts_ActiveOut`                             | both      | [REQ_USB_02][req-connections]  |
            | Wake request output: `assert_UsbWkupPorts_WakeReqOut`                            | both      | [REQ_USB_02][req-connections]  |
            | The module uses the AON clock: `check_UsbWakeupPorts_ModuleOnTheAonClock`        | structure | [REQ_USB_04][req-connections]  |
            | The module uses the AON reset: `check_UsbWakeupPorts_ModuleOnTheAonReset`        | structure | [REQ_USB_04][req-connections]  |
            | Module D+ input matches the USB D+ pad input: `assert_UsbWkupPorts_ModuleGetsDp` | both      | [REQ_USB_05a][req-connections] |
            | Module D- input matches the USB D- pad input: `assert_UsbWkupPorts_ModuleGetsDn` | both      | [REQ_USB_05a][req-connections] |

            **USB sense selection**

    % if shared_usb_sense:
            The module's VBUS input and the USB sense lane follow the shared selector, including its reset selection through the first accepted write.
    % else:
            The module's VBUS input and the USB sense lane follow the primary mux, including its reset selection through the first accepted write.
    % endif

            A cover selects a pad whose input differs from the reset-selected input and another allowed pad's input.

            | Check and planned assertion | Kind | Requirements |
            | --- | --- | --- |
            | Primary VBUS follows the USB sense selector: `assert_UsbWkupPorts_VbusMatchesSense` | both | [REQ_USB_05b][req-connections] |
            | Primary VBUS mux selects ${usb_sense_reset_source} through the first accepted write: `assert_UsbWkupPorts_Vbus${usb_sense_reset_check}` | both | [REQ_USB_05b][req-connections] |
    % if shared_usb_sense:
            | The secondary lane to usbdev follows the USB sense selector while powered and out of isolation: `assert_UsbWkupPorts_MainSenseMatchesSel` | both | [REQ_USB_05b][req-connections] |
            | Secondary USB sense mux selects ${usb_sense_reset_source} through the first accepted write while powered and out of isolation: `assert_UsbWkupPorts_MainSense${usb_sense_reset_check}` | both | [REQ_USB_05b][req-connections] |
    % else:
            | The primary lane to usbdev follows the USB sense selector: `assert_UsbWkupPorts_UsbdevSenseMatchesSel` | both | [REQ_USB_05b][req-connections] |
            | The primary lane to usbdev carries ${usb_sense_reset_source} through the first accepted write: `assert_UsbWkupPorts_UsbdevSense${usb_sense_reset_check}` | both | [REQ_USB_05b][req-connections] |
    % endif

            [req-module-ports]: ../doc/fpv/requirements.md#module-ports
            [req-connections]: ../doc/fpv/requirements.md#connections'''
      stage: V2
      priority: "2"
      tests: []
      features: ["REQ_USB_01", "REQ_USB_02", "REQ_USB_04", "REQ_USB_05a", "REQ_USB_05b"]
    }
    {
      name: usb_wakeup
      desc: '''**Activation and reset**

            The checks cover transitions into and out of the active state and the effects of AON reset.
    % if topname == "englishbreakfast":
            The checks act at the Pinmux IP boundary because the CW305 and Verilator USB stubs hold the suspend request and wake acknowledge low.
    % endif

            | Check and planned assertion                                                                                | Kind     | Requirements                        |
            | ---                                                                                                        | ---      | ---                                 |
            | Out of reset, a suspend request activates the inactive module: `assert_UsbWkup_SuspendReqActivates`        | forward  | [REQ_USB_06a][req-the-active-state] |
            | Out of reset, only a suspend request can activate the module: `assert_UsbWkup_ActivationNeedsSuspendReq`   | backward | [REQ_USB_06a][req-the-active-state] |
            | Out of reset, a wake acknowledge deactivates the active module: `assert_UsbWkup_WakeAckDeactivates`        | forward  | [REQ_USB_06b][req-the-active-state] |
            | Out of reset, only a wake acknowledge can deactivate the module: `assert_UsbWkup_DeactivationNeedsWakeAck` | backward | [REQ_USB_06b][req-the-active-state] |
            | AON reset clears the active state: `assert_UsbWkup_AonResetClearsActive`                                   | forward  | [REQ_USB_07][req-the-active-state]  |
            | AON reset clears the registered bus-not-idle event: `assert_UsbWkup_AonResetClearsBusNotIdle`              | forward  | [REQ_USB_07][req-the-active-state]  |
            | AON reset clears the registered bus reset event: `assert_UsbWkup_AonResetClearsBusReset`                   | forward  | [REQ_USB_07][req-the-active-state]  |
            | AON reset clears the registered sense-lost event: `assert_UsbWkup_AonResetClearsSenseLost`                 | forward  | [REQ_USB_07][req-the-active-state]  |
            | AON reset clears the wakeup request: `assert_UsbWkup_AonResetClearsWakeReq`                                | forward  | [REQ_USB_07][req-the-active-state]  |

            **Captured pull-up enables**

            The checks cover inactive pass-through and retention of the captured enables while active with sense-lost clear.
            See the [USB suspend inputs][input-stability-assumption] for the capture conditions.
            The expected D+ pull-up state after VBUS loss remains open while the module is active.

            | Check and planned assertion                                                                                                         | Kind | Requirements                    |
            | ---                                                                                                                                 | ---  | ---                             |
            | D+ pull-up enable passes through while inactive: `assert_UsbWkup_DpPullupPassesWhileInactive`                                       | both | [REQ_USB_06d][req-the-pull-ups] |
            | D- pull-up enable passes through while inactive: `assert_UsbWkup_DnPullupPassesWhileInactive`                                       | both | [REQ_USB_06d][req-the-pull-ups] |
            | D+ pull-up enable matches its captured value while active before sense-lost: `assert_UsbWkup_DpPullupMatchesCapturePreLoss` | both | [REQ_USB_06e][req-the-pull-ups] |
            | D- pull-up enable matches its captured value while active before sense-lost: `assert_UsbWkup_DnPullupMatchesCapturePreLoss` | both | [REQ_USB_06e][req-the-pull-ups] |
            | The USB disconnect test and the wakeup module disagree on D+ after VBUS loss and before wake acknowledge. | gap | [REQ_USB_06k][req-the-pull-ups] |

            **Event model**

            The checks cover the response bound from raw USB inputs and verify that AON reset clears the filter history.
            Checks that depend on the expected pull-up after VBUS loss share the [open pull-up rule][req-the-pull-ups].

            | Check and planned assertion | Kind | Requirements |
            | --- | --- | --- |
            | AON reset clears the filtered bus-not-idle condition: `assert_UsbWkup_AonResetClearsBusNotIdleFilter` | forward | [REQ_USB_06f4][req-the-wake-events] |
            | AON reset clears the filtered bus reset condition: `assert_UsbWkup_AonResetClearsBusResetFilter` | forward | [REQ_USB_06f4][req-the-wake-events] |
            | AON reset clears the filtered sense-lost condition: `assert_UsbWkup_AonResetClearsSenseLostFilter` | forward | [REQ_USB_06f4][req-the-wake-events] |
            | Four equal synchronized samples update the filtered bus-not-idle condition: `assert_UsbWkup_BusNotIdleFilterUpdatesOnMatch` | forward | [REQ_USB_06f3][req-the-wake-events] |
            | The filtered bus-not-idle condition changes only after four equal synchronized samples: `assert_UsbWkup_BusNotIdleFilterNeedsAgreement` | backward | [REQ_USB_06f3][req-the-wake-events] |
            | Three equal synchronized samples update the filtered bus reset condition: `assert_UsbWkup_BusResetFilterUpdatesOnMatch` | forward | [REQ_USB_06f3][req-the-wake-events] |
            | The filtered bus reset condition changes only after three equal synchronized samples: `assert_UsbWkup_BusResetFilterNeedsAgreement` | backward | [REQ_USB_06f3][req-the-wake-events] |
            | Three equal synchronized samples update the filtered sense-lost condition: `assert_UsbWkup_SenseLostFilterUpdatesOnMatch` | forward | [REQ_USB_06f3][req-the-wake-events] |
            | The filtered sense-lost condition changes only after three equal synchronized samples: `assert_UsbWkup_SenseLostFilterNeedsAgreement` | backward | [REQ_USB_06f3][req-the-wake-events] |

            **Wake events and request**

            While active, a clear event bit takes the observed filter output even after VBUS loss, provided AON reset stays deasserted through the update.

            | Check and planned assertion | Kind | Requirements |
            | --- | --- | --- |
            | Persistent bus-not-idle condition sets its event while active: `assert_UsbWkup_HeldConditionSetsBusNotIdle` | forward | [REQ_USB_06f1][req-the-wake-events] |
            | Persistent bus reset condition sets its event while active: `assert_UsbWkup_HeldConditionSetsBusReset` | forward | [REQ_USB_06f1][req-the-wake-events] |
            | Persistent sense-lost condition sets its event while active: `assert_UsbWkup_HeldConditionSetsSenseLost` | forward | [REQ_USB_06f1][req-the-wake-events] |
            | While active, the module sets the clear bus-not-idle event bit at the next edge if its filtered condition is high: `assert_UsbWkup_BusNotIdleSetsNextEdge` | forward | [REQ_USB_06f2][req-the-wake-events] |
            | The bus-not-idle event rises only if its filtered condition was high in the preceding active cycle: `assert_UsbWkup_BusNotIdleEventOnlyAfterCondition` | backward | [REQ_USB_06f2][req-the-wake-events] |
            | While active, the module sets the clear bus reset event bit at the next edge if its filtered condition is high: `assert_UsbWkup_BusResetSetsNextEdge` | forward | [REQ_USB_06f2][req-the-wake-events] |
            | The bus reset event rises only if its filtered condition was high in the preceding active cycle: `assert_UsbWkup_BusResetEventOnlyAfterCondition` | backward | [REQ_USB_06f2][req-the-wake-events] |
            | While active, the module sets the clear sense-lost event bit at the next edge if its filtered condition is high: `assert_UsbWkup_SenseLostSetsNextEdge` | forward | [REQ_USB_06f2][req-the-wake-events] |
            | The sense-lost event rises only if its filtered condition was high in the preceding active cycle: `assert_UsbWkup_SenseLostEventOnlyAfterCondition` | backward | [REQ_USB_06f2][req-the-wake-events] |

            **Holding and clearing wake events**

            Inactive clearing still applies if a filter output is high.

            | Check and planned assertion                                                                                              | Kind    | Requirements                        |
            | ---                                                                                                                      | ---     | ---                                 |
            | The bus-not-idle event stays set while active: `assert_UsbWkup_BusNotIdleEventHeldWhileActive`                           | stable  | [REQ_USB_06h1][req-the-wake-events] |
            | The bus reset event stays set while active: `assert_UsbWkup_BusResetEventHeldWhileActive`                                | stable  | [REQ_USB_06h1][req-the-wake-events] |
            | The sense-lost event stays set while active: `assert_UsbWkup_SenseLostEventHeldWhileActive`                              | stable  | [REQ_USB_06h1][req-the-wake-events] |
            | Wake acknowledge while active clears the bus-not-idle event: `assert_UsbWkup_WakeAckClearsBusNotIdleEvent`               | forward | [REQ_USB_06h2][req-the-wake-events] |
            | Wake acknowledge while active clears the bus reset event: `assert_UsbWkup_WakeAckClearsBusResetEvent`                    | forward | [REQ_USB_06h2][req-the-wake-events] |
            | Wake acknowledge while active clears the sense-lost event: `assert_UsbWkup_WakeAckClearsSenseLostEvent`                  | forward | [REQ_USB_06h2][req-the-wake-events] |
            | The module clears the bus-not-idle event at the next edge while inactive: `assert_UsbWkup_InactiveClearsBusNotIdleEvent` | forward | [REQ_USB_08][req-the-wake-events]   |
            | The module clears the bus reset event at the next edge while inactive: `assert_UsbWkup_InactiveClearsBusResetEvent`      | forward | [REQ_USB_08][req-the-wake-events]   |
            | The module clears the sense-lost event at the next edge while inactive: `assert_UsbWkup_InactiveClearsSenseLostEvent`    | forward | [REQ_USB_08][req-the-wake-events]   |

            **Wake request**

            The wake request is checked against the set event bits.

            | Check and planned assertion                                                                                 | Kind     | Requirements                       |
            | ---                                                                                                         | ---      | ---                                |
            | A set USB wake event asserts the wake request: `assert_UsbWkup_EventSetsWakeReq`                            | forward  | [REQ_USB_06j][req-the-wake-events] |
            | The wake request stays low when all three USB wake events are clear: `assert_UsbWkup_NoWakeReqWithoutEvent` | backward | [REQ_USB_06j][req-the-wake-events] |

            [input-stability-assumption]: ../doc/fpv/#environment-assumptions
            [req-the-active-state]: ../doc/fpv/requirements.md#the-active-state
            [req-the-pull-ups]: ../doc/fpv/requirements.md#the-pull-ups
            [req-the-wake-events]: ../doc/fpv/requirements.md#the-wake-events'''
      stage: V2
      priority: "2"
      tests: []
      features: [
        "REQ_USB_06a",
        "REQ_USB_06b",
        "REQ_USB_07",
        "REQ_USB_06d",
        "REQ_USB_06e",
        "REQ_USB_06k",
        "REQ_USB_06f1",
        "REQ_USB_06f4",
        "REQ_USB_06h1",
        "REQ_USB_06h2",
        "REQ_USB_08",
        "REQ_USB_06f2",
        "REQ_USB_06f3",
        "REQ_USB_06j"
      ]
    }
% endif
% if enable_strap_sampling:
    {
      name: tap_strap_sampling
      desc: '''**Strap sampling**

            Pulse-driven and [continuous sampling][req-terms-used-in-the-strap-samp] are checked with system reset deasserted through capture.
            Both paths update strap 1 only when the latched debug enable is On.
            A cover targets pulse-driven capture with the DFT hold input high, which the chip wrappers tie low.
    % if topname == "englishbreakfast":
            Continuous sampling and strap 1 are checked at the IP boundary because English Breakfast ties the life cycle enables Off.
    % endif

            | Check and planned assertion | Kind | Requirements |
            | --- | --- | --- |
            | Strap 0 captures the pad value at the end of the cycle after the pulse, regardless of the hold input: `assert_TapStrap_Strap0SampledAtStrapPulse` | forward | [REQ_STRAP_01][req-sampling-at-the-strap-pulse] |
            | With the latched debug enable On, strap 1 captures the pad value at the end of the cycle after the pulse, regardless of the hold input: `assert_TapStrap_Strap1SampledAtStrapPulse` | forward | [REQ_STRAP_02a][req-sampling-at-the-strap-pulse] |
            | With the latched debug enable Off or invalid, strap 1 holds through the capture edge after the pulse, regardless of the hold input: `assert_TapStrap_Strap1HeldWithoutDebug` | stable | [REQ_STRAP_02b][req-sampling-at-the-strap-pulse] |
            | Continuous TAP strap sampling: `assert_TapStrap_ContinuousSampling` | both | [REQ_STRAP_03a][req-continuous-sampling], [REQ_STRAP_03b][req-continuous-sampling], [REQ_TAP_05a][req-life-cycle-enables-and-the-n] |

            **Stored values and reset**

            | Check and planned assertion | Kind | Requirements |
            | --- | --- | --- |
            | TAP straps held between samples: `assert_TapStrap_HeldBetweenSamples` | stable | [REQ_STRAP_05][req-between-samples-and-after-re], [REQ_STRAP_06][req-between-samples-and-after-re], [REQ_TAP_05a][req-life-cycle-enables-and-the-n], [REQ_STRAP_07][req-between-samples-and-after-re] |
            | Override ignored when the parameter is 0: `assert_TapStrap_OverrideIgnored` | forward | [REQ_STRAP_08][req-between-samples-and-after-re] |
            | TAP straps 0 before the first sample: `assert_TapStrap_ZeroBeforeFirstSample` | stable | [REQ_STRAP_06][req-between-samples-and-after-re] |
            | TAP straps outside the NDM reset: `check_TapStrapSampling_StrapsIgnoreNdmReset` | structure | [REQ_STRAP_07][req-between-samples-and-after-re] |

            [req-terms-used-in-the-strap-samp]: ../doc/fpv/requirements.md#terms-used-in-the-strap-sampling-requirements
            [req-sampling-at-the-strap-pulse]: ../doc/fpv/requirements.md#sampling-at-the-strap-pulse
            [req-continuous-sampling]: ../doc/fpv/requirements.md#continuous-sampling
            [req-life-cycle-enables-and-the-n]: ../doc/fpv/requirements.md#life-cycle-enables-and-the-ndm-reset
            [req-between-samples-and-after-re]: ../doc/fpv/requirements.md#between-samples-and-after-reset'''
      stage: V2S
      priority: "1"
      tests: []
      features: [
        "REQ_STRAP_01",
        "REQ_STRAP_02a",
        "REQ_STRAP_02b",
        "REQ_STRAP_03a",
        "REQ_STRAP_03b",
        "REQ_TAP_05a",
        "REQ_STRAP_05",
        "REQ_STRAP_06",
        "REQ_STRAP_07",
        "REQ_STRAP_08"
      ]
    }
    {
      name: dft_strap_sampling
      desc: '''**Sampling and reporting**

            The checks cover DFT strap capture and valid reporting after a strap pulse.
            Capture requires the synchronized DFT enable On and the hold input low in the cycle after the pulse.
    % if topname == "englishbreakfast":
            They apply at the IP boundary because English Breakfast ties DFT enable Off and both targets [tie the strap inputs low][req-pad-roles].
    % endif

            | Check and planned assertion | Kind | Requirements |
            | --- | --- | --- |
            | DFT straps sampled at the strap pulse: `assert_DftStrap_SampledAtStrapPulse` | forward | [REQ_DFT_01a][req-sampling], [REQ_DFT_01b][req-sampling], [REQ_TAP_05a][req-life-cycle-enables-and-the-n] |
            | DFT strap output changes only at a sample: `assert_DftStrap_OutChangesOnlyAtSample` | backward | [REQ_DFT_02a][req-between-samples], [REQ_DFT_02b][req-between-samples], [REQ_TAP_05a][req-life-cycle-enables-and-the-n] |

            **Held values and reset**

            | Check and planned assertion | Kind | Requirements |
            | --- | --- | --- |
            | A full reset clears the DFT strap bits, which stay 0 until the first sample: `assert_DftStrap_ZeroBeforeFirstSample` | stable | [REQ_DFT_03a][req-between-samples] |
            | A full reset clears the DFT valid bit, which stays 0 until the first sample: `assert_DftStrap_ValidZeroBeforeFirstSample` | stable | [REQ_DFT_03b][req-between-samples] |
            | DFT strap valid bit held until system reset: `assert_DftStrap_ValidHeldUntilFullReset` | stable | [REQ_DFT_02a][req-between-samples] |
            | DFT straps outside the NDM reset: `check_DftStrapSampling_StrapsIgnoreNdmReset` | structure | [REQ_DFT_02a][req-between-samples], [REQ_DFT_02b][req-between-samples] |

            [req-life-cycle-enables-and-the-n]: ../doc/fpv/requirements.md#life-cycle-enables-and-the-ndm-reset
    % if topname == "englishbreakfast":
            [req-pad-roles]: ../doc/fpv/requirements.md#configuration-and-notation
    % endif
            [req-sampling]: ../doc/fpv/requirements.md#sampling
            [req-between-samples]: ../doc/fpv/requirements.md#between-samples'''
      stage: V2S
      priority: "2"
      tests: []
      features: [
        "REQ_DFT_01a",
        "REQ_DFT_01b",
        "REQ_TAP_05a",
        "REQ_DFT_02a",
        "REQ_DFT_02b",
        "REQ_DFT_03a",
        "REQ_DFT_03b"
      ]
    }
    {
      name: debug_enable
      desc: '''**Set and clear**

            The checks cover how strap pulses and clears change the latched debug enable.
    % if topname == "englishbreakfast":
            At chip level, English Breakfast ties the life cycle debug and clear inputs Off and leaves the latched enable output unconnected.
    % endif

            | Check and planned assertion | Kind | Requirements |
            | --- | --- | --- |
            | A debug strap pulse without a clear sets the latched debug enable On in the next cycle: `assert_DbgEn_SampledAtStrapPulse` | forward | [REQ_DBG_01a][req-setting-and-holding], [REQ_TAP_05b][req-life-cycle-enables-and-the-n] |
            | The latched debug enable turns On only after a debug strap pulse without a clear: `assert_DbgEn_OnOnlyAfterStrapPulse` | backward | [REQ_DBG_01b][req-setting-and-holding], [REQ_TAP_05b][req-life-cycle-enables-and-the-n] |
            | A valid clear turns the latched debug enable Off in the next cycle, even if a debug strap pulse occurs with the clear: `assert_DbgEn_OffAfterClear` | forward | [REQ_DBG_03a][req-clearing] |
            | Latched debug enable held between strap pulses: `assert_DbgEn_HeldBetweenStrapPulses` | forward, stable | [REQ_DBG_02a1][req-setting-and-holding] |

            **Invalid clear**

            After an invalid clear, the enable settles Off unless a debug strap pulse intervenes.

            | Check and planned assertion | Kind | Requirements |
            | --- | --- | --- |
            | An invalid clear prevents the latched debug enable from being On in the next cycle, even if a debug strap pulse occurs with the clear: `assert_DbgEn_NotOnAfterInvalidClear` | forward | [REQ_DBG_03b][req-clearing] |
            | Off two cycles after an invalid clear: `assert_DbgEn_OffAfterInvalidClear` | forward | [REQ_DBG_03c][req-clearing] |
            | Invalid latched debug enable turns Off: `assert_DbgEn_InvalidTurnsOff` | forward | [REQ_DBG_02a2][req-setting-and-holding], [REQ_DBG_02b][req-setting-and-holding] |

            **Reset connection**

    % if topname == "englishbreakfast":
            The latched enable uses system reset, which stays deasserted in the [IP NDM reset case][req-clock-and-reset-domains].
            English Breakfast ties the chip-level NDM reset request low.
    % else:
            The latched enable uses system reset, which stays deasserted during [hardware-debug NDM reset][req-clock-and-reset-domains].
    % endif

            | Check and planned assertion | Kind | Requirements |
            | --- | --- | --- |
            | System reset sets the latched debug enable Off: `assert_DbgEn_OffAfterFullReset` | forward | [REQ_DBG_08a][req-setting-and-holding] |
            | System reset clears the latched debug enable, which stays Off until the first debug strap pulse: `assert_DbgEn_OffUntilFirstDebugStrapPulse` | stable | [REQ_DBG_08b][req-setting-and-holding] |
            | Latched debug enable outside the NDM reset: `check_DebugEnable_LatchedEnIgnoresNdmReset` | structure | [REQ_DBG_02b][req-setting-and-holding] |

            **Output encoding**

            | Check and planned assertion                                      | Kind           | Requirements                                         |
            | ---                                                              | ---            | ---                                                  |
            | Latched debug enable output encoding: `assert_DbgEn_OutEncoding` | legal, forward | [REQ_DBG_07a][req-output], [REQ_DBG_07b][req-output] |

            [req-life-cycle-enables-and-the-n]: ../doc/fpv/requirements.md#life-cycle-enables-and-the-ndm-reset
            [req-clock-and-reset-domains]: ../doc/fpv/requirements.md#clock-and-reset-domains
            [req-setting-and-holding]: ../doc/fpv/requirements.md#setting-and-holding
            [req-clearing]: ../doc/fpv/requirements.md#clearing
            [req-output]: ../doc/fpv/requirements.md#output'''
      stage: V2S
      priority: "1"
      tests: []
      features: [
        "REQ_DBG_08a",
        "REQ_DBG_08b",
        "REQ_DBG_01a",
        "REQ_TAP_05b",
        "REQ_DBG_01b",
        "REQ_DBG_03a",
        "REQ_DBG_03b",
        "REQ_DBG_03c",
        "REQ_DBG_02a1",
        "REQ_DBG_02a2",
        "REQ_DBG_02b",
        "REQ_DBG_07a",
        "REQ_DBG_07b"
      ]
    }
    {
      name: tap_select
      desc: '''**TAP selection and isolation**

            The checks cover life cycle, RISC-V and DFT TAP requests using the configured pad roles and each TAP's [enable conditions][req-tap-enable-conditions].
    % if topname == "englishbreakfast":
            At chip level, the life cycle and RISC-V requests are unconnected, and the DFT breakout has unconnected outputs.
    % endif

            | Check and planned assertion                                                                                 | Kind    | Requirements                                    |
            | ---                                                                                                         | ---     | ---                                             |
            | Request TCK follows the pad with registered enable 1 in either scan mode: `assert_TapSel_TckFollowsPad`     | forward | [REQ_TAP_01a][req-tap-requests]                 |
            | Request TCK is 0 with registered enable 0 in either scan mode: `assert_TapSel_TckLowWhenIsolated`           | forward | [REQ_TAP_01a][req-tap-requests]                 |
            | Request TMS follows the pad in the same cycle while enabled: `assert_TapSel_TmsFollowsPad`                  | forward | [REQ_TAP_01b][req-tap-requests]                 |
            | Request TDI follows the pad in the same cycle while enabled: `assert_TapSel_TdiFollowsPad`                  | forward | [REQ_TAP_01b][req-tap-requests]                 |
            | Request TMS is 0 while isolated: `assert_TapSel_TmsLowWhenIsolated`                                         | forward | [REQ_TAP_01c][req-tap-requests]                 |
            | Request TDI is 0 while isolated: `assert_TapSel_TdiLowWhenIsolated`                                         | forward | [REQ_TAP_01c][req-tap-requests]                 |
            | Request TRST_N follows the pad with registered enable 1 in functional mode: `assert_TapSel_TrstnFollowsPad` | forward | [REQ_TAP_01d][req-tap-requests]                 |
            | Request TRST_N is 0 with registered enable 0 in either scan mode: `assert_TapSel_TrstnLowWhenIsolated`      | forward | [REQ_TAP_01d][req-tap-requests]                 |
            | Only the On encoding permits the DFT TAP to be enabled: `assert_TapSel_DftEnableStrictOn`                   | both    | [REQ_TAP_05a][req-life-cycle-enables-and-the-n] |

            **Request timing**

            After startup, the request checks apply the current or registered enable to each field in both scan modes.
    % if topname == "englishbreakfast":
            The IP check can vary TRST_N, which the Verilator target [ties low][req-pad-roles].
    % endif
    % if enable_rram_tap:
            The scan-mode TRST_N check also covers the RRAM TAP.
    % endif
            Isolation is checked per field because TCK and TRST_N can still pass while the registered enable is high.

            | Check and planned assertion                                                                           | Kind      | Requirements                                                     |
            | ---                                                                                                   | ---       | ---                                                              |
            | TCK and TRST_N use the previous cycle's TAP enable: `assert_TapSel_TckTrstnExtendedOneCycle`          | both      | [REQ_TAP_01a][req-tap-requests], [REQ_TAP_01d][req-tap-requests] |
            | Selected scan TRST_N equals the system reset: `assert_TapSel_ScanTrstnFromSysRst`                     | both      | [REQ_TAP_13][req-tap-requests]                                   |
            | The scan TRST_N mux selects the system reset before TAP gating: `check_TapSel_ScanTrstnSelectsSysRst` | structure | [REQ_TAP_13][req-tap-requests]                                   |

    % if enable_rram_tap:
            **Independence from RRAM controls**

            The life cycle, RISC-V and DFT TAP enables and requests must stay independent of the RRAM controls.

            | Check and planned assertion                                                                                           | Kind | Requirements                          |
            | ---                                                                                                                   | ---  | ---                                   |
            | The other three TAP enables are independent of each RRAM control: `assert_TapSel_OtherTapsIgnoreRramControls`         | both | [REQ_RRAM_06a][req-enable-conditions] |
            | The other three TAP requests are independent of each RRAM control: `assert_TapSel_OtherTapRequestsIgnoreRramControls` | both | [REQ_RRAM_06b][req-enable-conditions] |
    % endif

            **Debug session stability**

            The RISC-V TAP enable must hold when the live debug enable changes with straps and latched debug enable fixed.
            A cover targets a live debug disable during an enabled JTAG session.

    % if topname == "englishbreakfast":
            The [reset structure check][reset-structure-check] covers IP NDM reset with primary reset asserted and system and AON resets deasserted.
            English Breakfast ties the NDM request low at chip level and uses system AON reset for the pinmux AON input.
    % else:
            The hardware-debug NDM case also uses the [reset structure check][reset-structure-check].
    % endif

            | Check and planned assertion | Kind | Requirements |
            | --- | --- | --- |
            | RISC-V TAP enable holds through live debug changes: `assert_TapSel_RvEnableIgnoresLiveDebug` | stable | [REQ_TAP_12a][req-life-cycle-enables-and-the-n] |
            | TAP selection outside the NDM reset: `check_TapSelect_TapSelectionOutsideTheNdmReset` | structure | [REQ_TAP_12b][req-life-cycle-enables-and-the-n] |
            | The reset structure and live-enable stability checks together verify that the RISC-V TAP stays enabled through ${"the IP NDM reset case" if topname == "englishbreakfast" else "hardware-debug NDM"} unless a clear or new strap selection intervenes. | structure, stable | [REQ_TAP_12b][req-life-cycle-enables-and-the-n] |

            [req-life-cycle-enables-and-the-n]: ../doc/fpv/requirements.md#life-cycle-enables-and-the-ndm-reset
            [req-tap-enable-conditions]: ../doc/fpv/requirements.md#tap-enable-conditions
            [reset-structure-check]: ../doc/fpv/#reset-structure-checks
    % if topname == "englishbreakfast":
            [req-pad-roles]: ../doc/fpv/requirements.md#configuration-and-notation
    % endif
    % if enable_rram_tap:
            [req-enable-conditions]: ../doc/fpv/requirements.md#enable-conditions
    % endif
            [req-tap-requests]: ../doc/fpv/requirements.md#tap-requests'''
      stage: V2S
      priority: "1"
      tests: []
      features: [
        "REQ_TAP_01a",
        "REQ_TAP_01b",
        "REQ_TAP_01c",
        "REQ_TAP_01d",
        "REQ_TAP_05a",
        "REQ_TAP_12b",
    % if enable_rram_tap:
        "REQ_RRAM_06a",
        "REQ_RRAM_06b",
    % endif
        "REQ_TAP_12a",
        "REQ_TAP_13"
      ]
    }
% endif
% if enable_strap_sampling and enable_rram_tap:
    {
      name: rram_tap_select
      desc: '''**Access conditions**

            RRAM TAP access requires `00` straps, a True RRAM selector and synchronized NVM debug On.

            **Control combinations**

            The checks cover all selector and NVM enable encodings and independence from the life cycle bypass enable and latched debug enable.

            | Check and planned assertion                                                                                                  | Kind   | Requirements                         |
            | ---                                                                                                                          | ---    | ---                                  |
            | RRAM enable follows the straps, selector and NVM enable: `assert_RramTapSel_EnableMatchesControls`                           | both   | [REQ_RRAM_04][req-enable-conditions] |
            | RRAM TAP kept enabled through a transition: `assert_RramTapSel_KeptEnabledInTransition`                                      | stable | [REQ_RRAM_07][req-enable-conditions] |
            | `lc_check_byp_en_i` and the latched debug enable leave RRAM selection unchanged: `assert_RramTapSel_EnableIgnoresDebugClear` | stable | [REQ_RRAM_07][req-enable-conditions] |
            | RRAM TAP isolated until an accepted write sets the selector to True: `assert_RramTapSel_IsolatedUntilFirstWrite`             | stable | [REQ_RRAM_05][req-enable-conditions] |
            | Reset isolates the RRAM TAP for every strap and life cycle enable value: `assert_RramTapSel_IsolatedAfterReset`              | stable | [REQ_RRAM_05][req-enable-conditions] |

            **Requests to the RRAM TAP**

            The IP run covers both values of the registered RRAM TAP enable in each scan mode.

            | Check and planned assertion | Kind | Requirements |
            | --- | --- | --- |
            | Request TCK follows the pad with registered enable 1 in either scan mode: `assert_RramTapSel_TckFollowsPad` | forward | [REQ_RRAM_09a][req-requests-to-the-rram-tap] |
            | Request TCK is 0 with registered enable 0 in either scan mode: `assert_RramTapSel_TckLowWhenIsolated` | forward | [REQ_RRAM_09a][req-requests-to-the-rram-tap] |
            | Request TMS follows the pad in the same cycle while enabled: `assert_RramTapSel_TmsFollowsPad` | forward | [REQ_RRAM_01a][req-requests-to-the-rram-tap] |
            | Request TDI follows the pad in the same cycle while enabled: `assert_RramTapSel_TdiFollowsPad` | forward | [REQ_RRAM_01a][req-requests-to-the-rram-tap] |
            | Request TMS is 0 while isolated: `assert_RramTapSel_TmsLowWhenIsolated` | forward | [REQ_RRAM_01b][req-requests-to-the-rram-tap] |
            | Request TDI is 0 while isolated: `assert_RramTapSel_TdiLowWhenIsolated` | forward | [REQ_RRAM_01b][req-requests-to-the-rram-tap] |
            | Request TRST_N follows the pad with registered enable 1 in functional mode: `assert_RramTapSel_TrstnFollowsPad` | forward | [REQ_RRAM_09b][req-requests-to-the-rram-tap] |
            | Request TRST_N is 0 with registered enable 0 in either scan mode: `assert_RramTapSel_TrstnLowWhenIsolated` | forward | [REQ_RRAM_09b][req-requests-to-the-rram-tap] |
            | TCK and TRST_N use the previous cycle's RRAM TAP enable: `assert_RramTapSel_TckTrstnExtendedOneCycle` | both | [REQ_RRAM_09a][req-requests-to-the-rram-tap], [REQ_RRAM_09b][req-requests-to-the-rram-tap] |

            **Other TAPs**

            The `tap_select` checks vary both RRAM controls while observing the other TAP enables and requests.

            [req-enable-conditions]: ../doc/fpv/requirements.md#enable-conditions
            [req-requests-to-the-rram-tap]: ../doc/fpv/requirements.md#requests-to-the-rram-tap'''
      stage: V2S
      priority: "2"
      tests: []
      features: [
        "REQ_RRAM_09a",
        "REQ_RRAM_01a",
        "REQ_RRAM_01b",
        "REQ_RRAM_09b",
        "REQ_RRAM_04",
        "REQ_RRAM_07",
        "REQ_RRAM_05"
      ]
    }
% endif
% if enable_strap_sampling:
    {
      name: jtag_pad
      desc: '''**Pad override**

    % if enable_boundary_scan_bypass:
            The checks cover JTAG override on awake and asleep pads when their TAP is enabled and [boundary scan bypass][req-boundary-scan-bypass] is inactive.
    % else:
            The checks cover JTAG override on awake and asleep pads when their TAP is enabled.
    % endif

            | Check and planned assertion                                                               | Kind    | Requirements                     |
            | ---                                                                                       | ---     | ---                              |
            | The TCK, TMS, TDI and TRST_N pad output enables are 0: `assert_JtagPad_InPadsNotDriven`   | forward | [REQ_TAP_07a][req-the-jtag-pads] |
            | The TCK, TMS, TDI and TRST_N pad output data values are 0: `assert_JtagPad_InPadDataZero` | forward | [REQ_TAP_07b][req-the-jtag-pads] |
            | The TMS, TDI and TDO pad attributes are 0: `assert_JtagPad_AttrOverride`                  | forward | [REQ_TAP_08a][req-the-jtag-pads] |
            | TCK and TRST_N set `schmitt_en` to 1 and all other attributes to 0: `assert_JtagPad_TckTrstnAttrs` | forward | [REQ_TAP_08b][req-the-jtag-pads] |

            **TAP responses and pad registers**

            The TDO checks distinguish the selected TAP response from different responses on deselected TAPs.
    % if topname == "englishbreakfast":

            English Breakfast supplies default life cycle and RISC-V responses and ties the DFT response low at chip level.
    % endif

            JTAG selection must leave the pad attribute registers unchanged.

            | Check and planned assertion                                                                        | Kind     | Requirements                      |
            | ---                                                                                                | ---      | ---                               |
            | TDO pad output enable follows the enabled TAP response: `assert_JtagPad_TdoOeFollowsEnabledTap`    | both     | [REQ_TAP_06a1][req-the-jtag-pads] |
            | TDO pad output data follows the enabled TAP response: `assert_JtagPad_TdoFollowsEnabledTap`        | both     | [REQ_TAP_06a2][req-the-jtag-pads] |
            | JTAG attribute registers unchanged by a TAP: `assert_JtagPad_AttrRegsUnchangedByTap`               | stable   | [REQ_TAP_09][req-the-jtag-pads]   |
            | Stored JTAG pad attributes change only on a write or reset: `assert_JtagPad_AttrChangeOnlyOnWrite` | backward | [REQ_TAP_09][req-the-jtag-pads]   |

    % if enable_boundary_scan_bypass:
            [req-boundary-scan-bypass]: ../doc/fpv/requirements.md#boundary-scan-bypass-requirements
    % endif
            [req-the-jtag-pads]: ../doc/fpv/requirements.md#the-jtag-pads'''
      stage: V2S
      priority: "2"
      tests: []
      features: [
        "REQ_TAP_06a1",
        "REQ_TAP_06a2",
        "REQ_TAP_07a",
        "REQ_TAP_07b",
        "REQ_TAP_08a",
        "REQ_TAP_08b",
        "REQ_TAP_09"
      ]
    }
% endif
% if enable_boundary_scan_bypass:
    {
      name: boundary_scan_bypass
      desc: '''**Primary mux**

            Each pad's bypass enable selects its final path after retention${" and JTAG" if enable_strap_sampling else ""}.
            Covers distinguish the two paths, including on retained pads and adjacent pads with different selections.

            | Check and planned assertion                                                                  | Kind | Requirements                              |
            | ---                                                                                          | ---  | ---                                       |
            | Final pad data follows its selected path: `assert_Bscan_FinalDataMatchesSelectedPath`        | both | [REQ_BSCAN_01a][req-boundary-scan-bypass] |
            | Final pad output enable follows its selected path: `assert_Bscan_FinalOeMatchesSelectedPath` | both | [REQ_BSCAN_01b][req-boundary-scan-bypass] |
            | Final pad attributes follow their selected path: `assert_Bscan_FinalAttrMatchesSelectedPath` | both | [REQ_BSCAN_01c][req-boundary-scan-bypass] |

            **Secondary gating and masks**

            The checks cover independent pad requests across all life cycle DFT encodings and attribute masks for the applicable MIO and DIO pad types.

            | Check and planned assertion                                                                         | Kind    | Requirements                              |
            | ---                                                                                                 | ---     | ---                                       |
            | Only synchronized On and the pad's own request enable its bypass: `assert_Bscan_StrictPerPadEnable` | both    | [REQ_BSCAN_02a][req-boundary-scan-bypass] |
            | Supported bypass attribute bits equal the requested bits: `assert_Bscan_BypassAttrMatchesWarlMask`  | forward | [REQ_BSCAN_05a][req-boundary-scan-bypass] |
            | Unsupported bypass attribute bits are 0: `assert_Bscan_UnsupportedBypassAttrBitsZero`               | forward | [REQ_BSCAN_05b][req-boundary-scan-bypass] |

    % if topname == "earlgrey":
            **Signal connections**

            The checks trace Earl Grey's life cycle DFT connection, the synchronizer's clock and reset, and the bypass fields to their matching pads.

            | Check and planned assertion                                                                                    | Kind      | Requirements                              |
            | ---                                                                                                            | ---       | ---                                       |
            | The life cycle DFT enable reaches the secondary synchronizer input: `check_Bscan_TopLifeCycleEnableConnection` | structure | [REQ_BSCAN_02b][req-boundary-scan-bypass] |
            | Each secondary bypass field reaches the matching primary pad: `check_Bscan_PartitionConnections`               | structure | [REQ_BSCAN_02c][req-boundary-scan-bypass] |

    % endif
            **Combined-wrapper tie-offs**

            `check_Bscan_OpenSourceHooksTiedLow` checks the wrapper tie-offs.
            The pads stay on the ordinary path even when synchronized DFT enable is On.

            | Check and planned assertion | Kind | Requirements |
            | --- | --- | --- |
            | Open-source pad data follows the ordinary path even with the life cycle DFT enable On: `assert_Bscan_OpenSourcePassesOrdinaryData` | both | [REQ_BSCAN_01a][req-boundary-scan-bypass] |
            | Open-source pad output enable follows the ordinary path even with the life cycle DFT enable On: `assert_Bscan_OpenSourcePassesOrdinaryOe` | both | [REQ_BSCAN_01b][req-boundary-scan-bypass] |
            | Open-source pad attributes follow the ordinary path even with the life cycle DFT enable On: `assert_Bscan_OpenSourcePassesOrdinaryAttr` | both | [REQ_BSCAN_01c][req-boundary-scan-bypass] |

            **DFT integration**

            These checks apply to DFT-inserted integration under the [interface conditions][input-stability-assumption].
            Covers exercise reset and isolation release.
    % if enable_strap_sampling:
            They also target a JTAG pad excluded from bypass while another pad uses bypass.
    % endif

            | Requirement | Integration owner and check |
            | --- | --- |
            | [REQ_BSCAN_03a][req-boundary-scan-bypass] | DFT integration checks that Main isolation clamps each bypass enable at the primary to 0 (`check_Bscan_DftEnableIsolation`). |
            | [REQ_BSCAN_03b][req-boundary-scan-bypass] | DFT integration checks that requests stay at 0 while Main reset is asserted, including after isolation releases (`assert_Bscan_DftEnableZeroThroughReset`). |
            | [REQ_BSCAN_04][req-boundary-scan-bypass] | DFT integration checks that bypass stays disabled for the controlling TAP's JTAG pads (`assert_Bscan_DftControllingTapPadsExcluded`). |

            [req-boundary-scan-bypass]: ../doc/fpv/requirements.md#boundary-scan-bypass-requirements
            [input-stability-assumption]: ../doc/fpv/#environment-assumptions'''
      stage: V2S
      priority: "2"
      tests: []
      features: [
        "REQ_BSCAN_01a",
        "REQ_BSCAN_01b",
        "REQ_BSCAN_01c",
        "REQ_BSCAN_02a",
    % if topname == "earlgrey":
        "REQ_BSCAN_02b",
        "REQ_BSCAN_02c",
    % endif
        "REQ_BSCAN_05a",
        "REQ_BSCAN_05b",
        "REQ_BSCAN_03a",
        "REQ_BSCAN_03b",
        "REQ_BSCAN_04"
      ]
    }
% endif
<%\
has_mio_input_defaults = any("default_pad" in port or "default_const" in port
                             for port in mio_periph_ins)
has_mio_output_defaults = any("default_pad" in port for port in mio_periph_outs)
can_override_mio_input_defaults = enable_strap_sampling and any(
    "default_pad" in port for port in mio_periph_ins
)
%>\
    {
      name: reset_state
      desc: '''**Reset routes**

            Reset routes apply from primary reset through each selector's first accepted write.
            The output checks use [normal routing][req-terms-used-in-the-output-sel].
% if can_override_mio_input_defaults:
            The input checks cover cases where a reset selection overlaps a target's [JTAG pad roles][req-post-reset-selection] and JTAG masks the input.
% endif

            | Check and planned assertion | Kind | Requirements |
            | --- | --- | --- |
            | Post-reset input selection: `assert_ResetState_PostResetInSel` | both, stable | ${"[REQ_IN_06a][req-post-reset-selection], " if has_mio_input_defaults else ""}[REQ_IN_06c][req-post-reset-selection] |
% if can_override_mio_input_defaults:
            | Classify reset selections against the target's JTAG pad roles: `check_ResetState_JtagInputResetRoutes` | structure | [REQ_IN_06b][req-post-reset-selection] |
            | A JTAG-overridden reset selection gives 0 for each overlapping route: `assert_ResetState_JtagInputResetRouteMasked` | forward | [REQ_IN_06b][req-post-reset-selection] |
% endif
            | Post-reset output selection: `assert_ResetState_PostResetOutSel` | both, stable | ${"[REQ_OUT_04a1][req-post-reset-output-selection], [REQ_OUT_04a2][req-post-reset-output-selection], " if has_mio_output_defaults else ""}[REQ_OUT_04b1][req-post-reset-output-selection] |
            | Output 0 after reset for pads with no default: `assert_ResetState_NoDefaultOutZero` | stable | [REQ_OUT_04b2][req-post-reset-output-selection] |

            **Reset connections and updates**

            The checks cover the primary reset connections and whether ${"system or " if enable_strap_sampling else ""}AON reset can change a stored primary clock-domain field without an accepted software write or hardware write.

            | Check and planned assertion | Kind | Requirements |
            | --- | --- | --- |
            | Primary fields hold through other resets: check reset and update paths against the field update rules | structure, stable | [REQ_REG_01d][req-register-fields] |
            | Registers outside the ${"system and AON resets" if enable_strap_sampling else "AON reset"}: `check_ResetState_RegsIgnore${"SysAndAonResets" if enable_strap_sampling else "AonReset"}` | structure | [REQ_SLP_05a][req-clearing-the-status-bit], [REQ_REG_01d][req-register-fields], [REQ_LOCK_01b][req-regwens]${", [REQ_TAP_09][req-the-jtag-pads]" if enable_strap_sampling else ""} |

            [req-clearing-the-status-bit]: ../doc/fpv/requirements.md#clearing-the-status-bit
            [req-register-fields]: ../doc/fpv/requirements.md#register-fields
% if enable_strap_sampling:
            [req-the-jtag-pads]: ../doc/fpv/requirements.md#the-jtag-pads
% endif
            [req-post-reset-selection]: ../doc/fpv/requirements.md#post-reset-selection
            [req-post-reset-output-selection]: ../doc/fpv/requirements.md#post-reset-output-selection
            [req-terms-used-in-the-output-sel]: ../doc/fpv/requirements.md#terms-used-in-the-output-selection-requirements
            [req-regwens]: ../doc/fpv/requirements.md#regwens'''
      stage: V2
      priority: "2"
      tests: []
      features: [
% if has_mio_input_defaults:
        "REQ_IN_06a",
% endif
% if can_override_mio_input_defaults:
        "REQ_IN_06b",
% endif
        "REQ_IN_06c",
% if has_mio_output_defaults:
        "REQ_OUT_04a1",
        "REQ_OUT_04a2",
% endif
        "REQ_OUT_04b1",
        "REQ_OUT_04b2",
        "REQ_SLP_05a",
        "REQ_REG_01d",
        "REQ_LOCK_01b",
% if enable_strap_sampling:
        "REQ_TAP_09",
% endif
      ]
    }
    {
      name: register_block
      desc: '''**Checker basis**

            The [CSR checks][csr-checker] cover register access, reset and locks.

            **Primary register checks**

            The primary holds the selectors and locks${" for both partitions" if topname == "earlgrey" else ""}.

            | Requirement                         | Planned check                                                                                                                           |
            | ---                                 | ---                                                                                                                                     |
            | [REQ_REG_01a][req-register-fields]  | Compare stored fields with their reset values.                                                                                          |
            | [REQ_REG_01b1][req-register-fields] | Check that each accepted write updates the field as its access type specifies when hardware does not write the field in the same cycle. |
            | [REQ_REG_01b4][req-register-fields] | When software and hardware write a field together, check that the result follows its access type and update priority.                   |
            | [REQ_REG_01c][req-register-fields]  | Compare successful read responses with field access rules.                                                                              |

            **Updates to the AON copy**

            | Requirement | Planned check |
            | --- | --- |
            | [REQ_REG_01b2][req-register-fields] | Use `wakeup_sync` to check that an accepted write reaches the AON copy within the response bound. |
            | [REQ_REG_01b3][req-register-fields] | On arrival at the AON copy, `wakeup_sync` compares the field with the expected value from its access type and the priority of any simultaneous hardware write. |

            **TL-UL error responses**

            | Requirement | Planned check |
            | --- | --- |
            | [REQ_BUS_02a][req-tl-ul-responses] | The `tlul_bus` checker matches each error response to its request and evaluates the error conditions from that request and the register map. |
            | [REQ_BUS_10a][req-error-conditions] | Expect errors for unsupported opcodes. |
            | [REQ_BUS_10b1][req-error-conditions], [REQ_BUS_10b2][req-error-conditions], [REQ_BUS_10b3][req-error-conditions] | Expect errors for illegal size, alignment or masks. |
            | [REQ_BUS_10c][req-error-conditions] | Expect an error when a subword write uses an address that is not word aligned. |
            | [REQ_BUS_10d][req-error-conditions] | Expect an error if a write omits any byte enable from byte 0 through the byte containing the highest field bit. |
            | [REQ_BUS_10e][req-error-conditions] | Expect errors when the low address bits select an unmapped word. |
            | [REQ_BUS_10f][req-error-conditions] | Expect errors for instruction type encodings other than `MuBi4False`. |
            | [REQ_BUS_11][req-writes-with-an-error-respons] | Use `tlul_bus` and CSR checks to exclude software updates on rejected writes. |

            **Register write enables**

            | Requirement                              | Planned check                                                                                             |
            | ---                                      | ---                                                                                                       |
            | [REQ_LOCK_01a][req-regwens]              | Check that primary reset sets each REGWEN's `EN` bit to 1.                                                |
            | [REQ_LOCK_01b][req-regwens]              | Check that an accepted write of 0 to a REGWEN locks all of its protected registers.                       |
            | [REQ_LOCK_01b][req-regwens]              | Check that the REGWEN stays at 0 until primary reset and use `reset_state` to trace its reset connection. |
            | [REQ_LOCK_01c][req-regwens]              | Check that writing 1 to a cleared REGWEN leaves its `EN` bit at 0.                                        |
            | [REQ_LOCK_02][req-locked-down-registers] | Check that writes leave locked registers unchanged.                                                       |

            [req-register-fields]: ../doc/fpv/requirements.md#register-fields
            [req-locked-down-registers]: ../doc/fpv/requirements.md#locked-down-registers
            [req-error-conditions]: ../doc/fpv/requirements.md#error-conditions
            [req-tl-ul-responses]: ../doc/fpv/requirements.md#tl-ul-responses
            [req-writes-with-an-error-respons]: ../doc/fpv/requirements.md#writes-with-an-error-response
            [req-regwens]: ../doc/fpv/requirements.md#regwens
            [csr-checker]: ../doc/fpv/#csr-checker'''
      stage: V2
      priority: "2"
      tests: []
      features: [
        "REQ_REG_01a",
        "REQ_REG_01b1",
        "REQ_REG_01b2",
        "REQ_REG_01b3",
        "REQ_REG_01b4",
        "REQ_REG_01c",
        "REQ_BUS_02a",
        "REQ_BUS_10a",
        "REQ_BUS_10b1",
        "REQ_BUS_10b2",
        "REQ_BUS_10b3",
        "REQ_BUS_10c",
        "REQ_BUS_10d",
        "REQ_BUS_10e",
        "REQ_BUS_10f",
        "REQ_BUS_11",
        "REQ_LOCK_01a",
        "REQ_LOCK_01b",
        "REQ_LOCK_01c",
        "REQ_LOCK_02"
      ]
    }
  ]
}
