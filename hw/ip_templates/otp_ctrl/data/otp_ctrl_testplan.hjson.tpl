// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0
<%
any_integrity = any(part["integrity"] for part in otp_mmap["partitions"])
%>\
{
  name: "otp_ctrl"
  import_testplans: ["hw/dv/tools/dvsim/testplans/csr_testplan.hjson",
                     "hw/dv/tools/dvsim/testplans/mem_testplan.hjson",
                     "hw/dv/tools/dvsim/testplans/intr_test_testplan.hjson",
                     "hw/dv/tools/dvsim/testplans/alert_test_testplan.hjson",
                     "hw/dv/tools/dvsim/testplans/tl_device_access_types_testplan.hjson",
                     "hw/dv/tools/dvsim/testplans/sec_cm_count_testplan.hjson",
                     "hw/dv/tools/dvsim/testplans/sec_cm_fsm_testplan.hjson",
                     "hw/dv/tools/dvsim/testplans/stress_all_with_reset_testplan.hjson",
                     "otp_ctrl_sec_cm_testplan.hjson"]
  testpoints: [
    {
      name: wake_up
      desc: '''
            Wake_up test walks through otp_ctrl's power-on initialization, read, program, and
            digest functionalities.

            - drive pwrmgr's request pin to trigger OTP initialization after reset, check status
              after OTP initialization
            - write all-ones to a random address within OTP partition 0, wait until this operation
              completes
            - read out the random selected write address, check if the readout value is all-ones
            - trigger a digest calculation for a Software partition, check if the OtpError
              interrupt is set
            - trigger a digest calculation for a non-software partition, expect operation completes
              without the OtpError interrupt
            - read out secrets through the hardware interfaces
            '''
      stage: V1
      tests: ["otp_ctrl_wake_up"]
    }
    {
      name: smoke
      desc: '''
            OTP_CTRL smoke test provisions and locks partitions.

            - drive pwrmgr's request pin to trigger OTP initialization after reset, check status
              after OTP initialization
            - randomly read out keys pertaining to `key_manager`, `flash`, `sram`, `otbn`
            - randomly issue LC program request
            - write random values to random addresses within each OTP partition
            - read out the random selected write addresses, check if the readout values are expected
            - during read and write operations, check if direct_access_regwen is correctly set by HW
            - perform a system-level reset and check corresponding CSRs are set correctly
            - lock all partitions except life_cycle by triggering digest calculations
            - read back and verify the digest
            - perform a system-level reset to verify the corresponding CSRs exposing the digests
              have been populated

            **Checks**:
            - Assertion checks to ensure vendor specific I/Os: `otp_vendor_test_status_o`,
              `otp_vendor_test_ctrl_i`, `cio_test_o`, and `cio_test_en_o` are connected currently
              with `lc_dft_en_i` On and Off.
            '''
      stage: V1
      tests: ["otp_ctrl_smoke"]
    }
    {
      name: bkdr_write_partitions
      desc: '''
            Provision the buffered partitions through the `otp_ctrl_mem_bkdr_util_pkg` helpers
            that top-level environments use to preload OTP, and check that the hardware accepts
            the result.

            - backdoor write random contents and the matching digest into every buffered
              partition through `otp_write_<partition>_partition()`
            - drive pwrmgr's request pin to trigger OTP initialization, expect it to complete
            - check that no partition reports an error and that every digest CSR exposes the
              backdoor-written digest
            '''
      stage: V2
      tests: ["otp_ctrl_bkdr_write_partitions"]
    }
    {
      name: dai_access_partition_walk
      desc: '''
            Similar to UVM's memory walk test, this test ensures every address in each partition
            can be accessed successfully via DAI and TLUL interfaces according to its access policy.
            '''
      stage: V2
      tests: ["otp_ctrl_partition_walk"]
    }
    {
      name: sw_window_access
      desc: '''
            Program random words of each unbuffered partition through the DAI, then read the
            `SW_CFG_WINDOW` at the first, last and random words of every partition, and past the
            last partition if the window extends beyond it.

            **Checks**:
            - A read in an unbuffered partition returns the OTP data.
            - A read in a buffered partition, in the life cycle partition or past the last
              partition gets an error response, and STATUS read right after it is unchanged.
            - A read of a programmed word after each error response returns its data.
            '''
      stage: V2
      tests: ["otp_ctrl_sw_window_access"]
    }
    {
      name: init_fail
      desc: '''
            Based on OTP_CTRL smoke test, this test creates OTP_CTRL's initialization failure:
            - write and read OTP memory via DAI interface
            - randomly issue DAI digest command to lock HW partitions
            - keep writing to OTP memory via DAI interface without asserting reset
% if any_integrity:
            - if digests are not locked, backdoor inject ECC correctable or uncorrectable errors
% else:
            - if digests are not locked, backdoor inject ECC errors; no partition has integrity, so
              a flipped data bit in a partition with a locked hardware digest fails its digest
              check
% endif
            - issue reset and power initialization
% if any_integrity:
            - if the injected errors are all correctable errors, disable the `lc_bypass_chk_en`
              after LC program request to create an LC partition check failure
% else:
            - if no digest check failed, disable the `lc_bypass_chk_en` after LC program request
              to create an LC partition check failure
% endif

            If fatal error is triggered, this test will check:
            - OTP initialization failure triggers fatal alert
            - `status`, `intr_state`, `err_code` CSRs reflect correct fatal error

            If OTP initialization finished without any fatal error, this test will check:
            - OTP initialization finishes with power init output goes to 1
% if any_integrity:
            - `status`, `intr_state`, `err_code` CSRs reflect ECC correctable error
% else:
            - `status` CSR reflects no error
% endif
            '''
      stage: V2
      tests: ["otp_ctrl_init_fail"]
    }
    {
      name: partition_check
      desc: '''
            Randomly program the partition check related CSRs including:
            - `check_timeout`
            - `integrity_check_period`
            - `consistency_check_period`
            - `check_trigger`

            Create a failure scenario by randomly picking one of these three methods:
% if any_integrity:
            - inject ECC errors into the OTP macro via backdoor
% else:
            - inject ECC errors into the OTP macro via backdoor; no partition has integrity, so the
              consistency check fails on flipped data bits
% endif
            - set the `check_timeout` CSR with a very small value
            - write to a random OTP partition after digest is issued but before reset is asserted

            **Checks**:
            - the corresponding alerts are triggered
            - the error_code register is set correctly
            Note that due to limited simulation time, for background checks, this test only write
            random value that is less than 20 to the check period.
            '''
      stage: V2
      tests: ["otp_ctrl_check_fail", "otp_ctrl_background_chks"]
    }
    {
      name: regwen_during_otp_init
      desc: '''
            The `direct_access_regwen` is a RO register which controls the write-enable of other
            registers. It is not verified by the common CSR tests. HW sets it to 0 when the DAI
            interface is busy.

            Stimulus and checks:
            - randomly read `direct_access_regwen` and verify that it returns 0 during OTP
              initialization
            - verify that the writes to the registers controlled by it do not go through during OTP
              initialization
            '''
      stage: V2
      tests: ["otp_ctrl_regwen"]
    }
    {
      name: partition_lock
      desc: '''
            This test will cover two methods of locking read and write: digest calculation and CSR
            write. After locking the partitions, issue read or program sequences and check if the
            operations are locked correctly, and check if the `AccessError` is set.
            '''
      stage: V2
      tests: ["otp_ctrl_dai_lock"]
    }
    {
      name: interface_key_check
      desc: '''
            OTP_CTRL will generate keys to `flash`, `sram`, and `otbn` upon their requests.
            Based on the DAI access sequence, this test will run key requests sequence in
            parallel, and check if correct keys are generated.
            '''
      stage: V2
      tests: ["otp_ctrl_parallel_key_req"]
    }
    {
      name: lc_interactions
      desc: '''
            Verify the protocols between OTP_CTRL and LC_CTRL. Based on the DAI access sequence,
            run the following sequences in parallel:

            - request a LC state transition via the programming interface
            - enable the `lc_escalation_en` signal
            - issue DAI `ZEROIZE` commands to zeroizable partitions while LC state transitions
              are requested

            **Checks**:
            - if the LC program request has `AccessError`, check the LC program response sets
              the `error` bit to 1
            - if `lc_escalation_en` is enabled, verify that alert is triggered and OTP_CTRL entered
              terminal state
            - if a `ZEROIZE` command and a LC program request overlap, the operation already in
              progress completes first, and when both compete for the next OTP access, the LC
              program request is served first; check the results of both operations and the
              order in which they complete
            '''
      stage: V2
      tests: ["otp_ctrl_parallel_lc_req", "otp_ctrl_parallel_lc_esc"]
    }
    { name: otp_dai_errors
      desc: '''
            Based on the otp_dai_lock test, this test will randomly run the following OTP errors:
            - DAI interface writes non-blank OTP address
            - DAI interface accesses LC partition
            - DAI interface writes HW digests
            - DAI interface writes non-empty memory

            **Checks**:
            - `err_code` and `status` CSRs
            - `otp_error` interrupt
            '''
      stage: V2
      tests: ["otp_ctrl_dai_errs"]
    }
    { name: otp_macro_errors
      desc: '''
            Randomly run the following OTP errors:
            - MacroError
% if any_integrity:
            - MacroEccCorrError
            - MacroEccUncorrError
% else:
            - ECC errors injected via backdoor, which no partition reports since none has
              integrity
% endif

            **Checks**:
            - `err_code` and `status` CSRs
            - `otp_error` interrupt
            - if the error is unrecoverable, verify that alert is triggered and OTP_CTRL entered
              terminal state
            '''
      stage: V2
      tests: ["otp_ctrl_macro_errs"]
    }
    {
      name: test_access
      desc: '''
            This test checks if the test access to OTP macro is connected correctly.

            **Stimulus and Checks**:
            - Write and check read results from the prim_tl_i/o.
            - Ensure no error or alert occurs from DUT.
            '''
      stage: V2
      tests: ["otp_ctrl_test_access"]
    }
    {
      name: stress_all
      desc: '''
            - combine above sequences in one test to run sequentially, except csr sequence
            - randomly add reset between each sequence
            '''
      stage: V2
      tests: ["{name}_stress_all"]
    }
    {
      name: sec_cm_additional_check
      desc: '''
            Verify the outcome of injecting faults to security countermeasures.

            Stimulus:
            As mentioned in `prim_count_check`, `prim_fsm_check` and `prim_double_lfsr_check`.

            Checks:
            - Check the value of status register according to where the fault is injected.
            - Check OTP_CTRL is locked after the fatal fault injection by trying to access OTP_CTRL
              via dai, kdi, and lci interfaces.
            '''
      stage: V2S
      tests: ["otp_ctrl_sec_cm"]
    }
    {
      name: otp_ctrl_low_freq_read
      desc: '''
            This test checks if OTP's read operation can operate successfully in a low clock
            frequency before the clock is calibrated.

            **Stimulus and Checks**:
            - Configure OTP_CTRL's clock to 6MHz low frequency.
            - Backdoor write OTP memory.
            - Use DAI access to read each memory address and compare if the value is correct.
            - If DAI address is in a SW partition, read and check again via TLUL interface.
            '''
      stage: V3
      tests: ["otp_ctrl_low_freq_read"]
    }
    {
      name: dai_zeroize
      desc: '''
            Verify zeroization of individual OTP words through the DAI `ZEROIZE` command.

            **Stimulus**:
            - Backdoor-load random data into a zeroizable partition, locked or unlocked.
            - Issue `ZEROIZE` via `DIRECT_ACCESS_CMD` on randomly chosen 64-bit words covering:
              - data words,
              - the digest field,
              - the zeroization marker field.
            - Issue `ZEROIZE` directly after a completed `DIGEST` command, without an intervening
              DAI `READ`, `WRITE` or reset, and after each of the other DAI commands.
            - While a `ZEROIZE` command is in progress, attempt writes to the DAI registers
              protected by `DIRECT_ACCESS_REGWEN`.
            - Wait for `otp_operation_done`, reading `STATUS` at random times while waiting.

            **Checks**:
            - The addressed word is fully set in the OTP macro (data and ECC bits), checked via
              backdoor.
            - `DIRECT_ACCESS_RDATA` holds the population count of the 64 data bits of the
              zeroized word, as read back from the OTP macro (64 for a fully zeroized word); it
              does not contain the word contents and is not descrambled.
            - The access is 64 bits wide, as all zeroizable partitions in the supported Earl Grey
              and Darjeeling configurations are secret partitions with 64-bit words, and the low
              address bits are ignored accordingly.
            - `ZEROIZE` succeeds regardless of the preceding DAI command, including directly after
              `DIGEST`, since every word in a zeroizable partition is always erasable.
            - While `ZEROIZE` is in progress, `STATUS.DAI_IDLE` and `DIRECT_ACCESS_REGWEN` are
              low, writes to `DIRECT_ACCESS_CMD`, `DIRECT_ACCESS_ADDRESS` and
              `DIRECT_ACCESS_WDATA` are ignored, and `pwr_otp_o.otp_idle` is low. All are
              restored once the command completes.
            - `STATUS` and `ERR_CODE` report no error for the DAI.
            '''
      stage: V2
      tests: []
    }
    {
      name: dai_zeroize_access_ctrl
      desc: '''
            Verify which addresses accept or reject a `ZEROIZE` command, and how the
            zeroization marker is protected against other DAI commands.

            **Stimulus**:
            - Issue `ZEROIZE` on random addresses in non-zeroizable partitions, including
              `LIFE_CYCLE`, and on out-of-range addresses.
            - Issue `ZEROIZE` on zeroizable partitions that are write-locked (non-zero digest)
              and/or read-locked.
            - Issue `ZEROIZE` in random life cycle states.
            - Issue DAI `WRITE` and `READ` commands to the zeroization marker.

            **Checks**:
            - Zeroize on a non-zeroizable partition or out-of-range address is rejected with
              `AccessError` in the DAI `ERR_CODE`, the `otp_error` interrupt fires, the OTP
              contents are unchanged and the DAI remains usable (no terminal error state).
            - Zeroize on a zeroizable partition succeeds regardless of its write or read lock.
            - Zeroize is not restricted by the life cycle state. TODO(#32272): Check that this
              matches the specification when that issue is resolved.
            - On a read-locked partition, `ZEROIZE` still sets `DIRECT_ACCESS_RDATA` to the set-bit
              count.
            - A DAI `WRITE` to the zeroization marker is always rejected with `AccessError`.
            - A DAI `READ` of the marker always succeeds, even when the partition is read-locked,
              returns the raw value without descrambling and does not raise ECC errors.
            '''
      stage: V2
      tests: []
    }
    {
      name: dai_zeroize_idempotent
      desc: '''
            Verify that `ZEROIZE` can be repeated on the same word, including retries after an
            incomplete zeroization.

            **Stimulus**:
            - Zeroize a random word, then issue `ZEROIZE` on the same address one or more times.
            - Incomplete zeroization: during a `ZEROIZE` command, inject a fault between the
              programming and the read-back of the word, or force a macro response with `NoError`
              and a data value whose population count is below `ZeroizationValidBound`. Then
              remove the fault and issue `ZEROIZE` on the same address again.

            **Checks**:
            - For a successfully zeroized word, every repetition completes without error, returns
              the same set-bit count and leaves the OTP contents unchanged.
            - For an incomplete zeroization, the command completes with `NoError` and returns the
              reduced set-bit count; the retry returns 64 and the word is fully set.
            '''
      stage: V2
      tests: []
    }
    {
      name: zeroize_check_disable
      desc: '''
            Verify how a successful zeroization affects background checks before the next reset.

            **Stimulus**:
            - Lock a zeroizable buffered partition, reset, and enable periodic integrity and
              consistency checks with short periods.
            - Zeroize one or more words of that partition while the periodic checks continue to
              run, and also trigger checks via `CHECK_TRIGGER`.
            - Include zeroizations that complete with `NoError` but return a set-bit count below
              `ZeroizationValidBound`, produced by fault injection or a forced macro response as
              in `dai_zeroize_idempotent`.
            - Include zeroizations that complete with a forced `MacroWriteBlankError` response, as
              in `zeroize_errors`.
            - After the zeroization, corrupt the partition's digest in the OTP macro via backdoor,
              so that an executed consistency check would detect a mismatch.
            - After the zeroization, corrupt the partition's buffered data, so that an executed
              integrity check would detect a mismatch.
            - Corrupt the digest of a non-zeroized partition in the OTP macro via backdoor.
            - Zeroize the digest word of a partition while a consistency check of that partition
              is in progress, and with the zeroization and the check's OTP read requested at the
              same time, without zeroizing the marker first.

            **Checks**:
            - After the first zeroization of a word in the partition that completes with
              `NoError`, consistency checks for that partition are no longer executed. This also
              applies if the returned set-bit count is below `ZeroizationValidBound`.
            - A consistency check that is no longer executed issues no read request for the
              partition on the OTP macro interface, and raises no `fatal_check_error` although
              the digest in the OTP macro was corrupted.
            - Integrity checks continue to run on the buffered data until reset: a corruption of
              the buffered data is detected with `CheckFailError` and `fatal_check_error`.
            - The buffered values of the partition, and the hardware outputs derived from them,
              remain unchanged until reset.
            - Checks on other, non-zeroized partitions are unaffected: a corrupted digest of such
              a partition is detected by its next consistency check with `CheckFailError` and
              `fatal_check_error`.
            - A zeroization that completes with `MacroWriteBlankError` does not disable checks:
              the next consistency check of the partition issues its OTP read and detects a
              corrupted digest with `CheckFailError` and `fatal_check_error`.
            - When the digest word is zeroized while a consistency check of the partition is in
              progress, or requested at the same time, the check does not raise a false
              `fatal_check_error`.
            '''
      stage: V2
      tests: []
    }
    {
      name: zeroize_init
      desc: '''
            Verify partition initialization depending on the zeroization marker.

            **Stimulus**:
            - Backdoor-load the zeroization marker of each zeroizable partition independently with
              a random number of set bits, including values just below, at and above
              `ZeroizationValidBound`, and with random partition contents including uncorrectable
              ECC errors in zeroized partitions.
            - Backdoor-load a marker with at least `ZeroizationValidBound` set bits while only
              some of the data words and the digest are zeroized, the rest keeping its original
              contents.
            - Backdoor-load a marker with fewer than `ZeroizationValidBound` set bits, combined
              with the following partition contents:
              - a locked partition with valid ECC throughout and a nonzero digest that does not
                match the partition contents,
              - a partition containing a fully zeroized word, which results in an uncorrectable
                ECC error when read with ECC enabled,
              - an unlocked partition with a blank digest and valid ECC throughout.
            - Force a `MacroError` response on the OTP macro interface for the marker read of a
              partition during initialization.
            - Trigger OTP initialization via the power manager interface.

            **Checks**:
            - Marker set-bit count >= `ZeroizationValidBound`: the partition is treated as
              zeroized: initialization completes without integrity check and without ECC errors,
              no periodic integrity or consistency checks run for it (observed as in
              `zeroize_check_disable`), and
              subsequent DAI reads of the partition use raw access without ECC checking.
            - A partition with a zeroized marker but incompletely zeroized contents is detected as
              zeroized and initializes without errors or alerts.
            - Marker set-bit count < `ZeroizationValidBound`: the partition is initialized and
              checked as a normal partition:
              - valid ECC with a mismatching nonzero digest: `CheckFailError` and
                `fatal_check_error`,
              - uncorrectable ECC error: `MacroEccUncorrError` and `fatal_macro_error`,
              - unlocked partition with a blank digest and valid ECC: successful initialization.
            - Each zeroizable partition is zeroized independently: the checks above are applied
              per partition, and each partition's result depends only on its own marker.
            - The marker is read raw at initialization and is not covered by the digest. A
              `MacroError` response on that read moves the partition into its terminal error state
              with `MacroError` and raises `fatal_macro_error`.
            - The hardware outputs of a zeroized partition carry its buffered data, i.e. the
              descrambled zeroized contents for secret partitions, and the associated valid
              signals follow the nonzero digest as for non-zeroized partitions (see #32271).
            '''
      stage: V2
      tests: []
    }
    {
      name: zeroize_interrupted
      desc: '''
            Verify that an interrupted zeroization can be detected and resumed.

            **Stimulus**:
            - Zeroize the marker of a partition first, then part of its words.
            - Assert reset or `lc_escalate_en` during a `ZEROIZE` command, while the word is being
              programmed, while it is being read back, and while the response is returned to the
              DAI.
            - Assert reset while the zeroization marker itself is being zeroized.
            - After reset, re-initialize and continue zeroizing the remaining words.

            **Checks**:
            - Escalation moves the DAI into its terminal error state and further DAI commands are
              rejected.
            - After reset, a partition whose marker was zeroized is detected as zeroized.
            - After reset, a partially set marker (below `ZeroizationValidBound`) leaves the
              partition non-zeroized; it initializes normally without alerts, since the marker
              is not covered by the digest, and zeroizing the marker again completes
              successfully.
            - Resumed zeroization completes successfully on all remaining words.
            - The programming state of the interrupted word is unknown, so the scoreboard does
              not predict its contents but updates its model of that word with a backdoor read
              after reset.
            '''
      stage: V2
      tests: []
    }
    {
      name: zeroize_errors
      desc: '''
            Verify error handling during zeroization.

            **Stimulus**:
            - Force `MacroError` and `MacroWriteBlankError` onto the OTP macro response interface
              during a `ZEROIZE` command, since the generic OTP macro model never returns an error
              for `ZEROIZE`.
            - After a recoverable error, issue `ZEROIZE` on the same address again.
            - Issue `ZEROIZE` after a fatal alert has been raised.

            **Checks**:
            - On a macro error response, the error code is reported in the DAI `ERR_CODE` and
              `DIRECT_ACCESS_RDATA` is not updated.
            - `MacroWriteBlankError` is recoverable: the DAI remains usable and a retry of the
              command succeeds. Checks for the partition stay enabled, observed as in
              `zeroize_check_disable`.
            - `MacroError` raises `fatal_macro_error` and escalates locally, moving the DAI into
              its terminal error state.
            - After a fatal alert, `ZEROIZE` commands are not executed: no request appears on the
              OTP macro interface and the addressed word in the OTP macro is unchanged, checked
              via backdoor.
            '''
      stage: V2
      tests: []
    }
    {
      name: zeroize_sec_cm
      desc: '''
            Verify the countermeasures protecting the zeroization state.

            **Stimulus**:
            - Force an invalid multi-bit value on the zeroization trigger that the DAI sends to a
              partition.
            - Force an invalid multi-bit value on a partition's zeroization indicator, or inject
              an error into its zeroization marker register.

            **Checks**:
            - An invalid zeroization trigger moves the DAI into its terminal error state with
              `FsmStateError`.
            - An invalid zeroization indicator or a marker register error moves the partition
              into its terminal error state with `FsmStateError` and raises `fatal_check_error`.
            - OTP_CTRL is locked afterwards, as checked in `sec_cm_additional_check`.

            Related countermeasures: `DAI.FSM.SPARSE`, `PART.FSM.SPARSE` and
            `PART.DATA_REG.INTEGRITY`. The multi-bit encoded zeroization trigger and indicator
            are not listed as a separate countermeasure.
            '''
      stage: V2S
      tests: []
    }
  ]

  covergroups: [
    {
      name: power_on_cg
      desc: '''Covers the following conditions when OTP_CTRL finishes power-on initialization:
            - whether `lc_escalation_en` is On
            - whether any partition (except life cycle partition) is locked
            '''
    }
  % if enable_nvm_key:
    {
      name: nvm_req_cg
      desc: '''Covers whether secret1 partition is locked during `nvm` data or address
            request.'''
    }
  % endif
    {
      name: sram_req_cg
      desc: '''Covers whether secret1 partition is locked during all `srams` key request.'''
    }
    {
      name: otbn_req_cg
      desc: '''Covers whether secret1 partition is locked during `otbn` key request.'''
    }
    {
      name: lc_prog_cg
      desc: '''Covers whether the error bit is set during LC program request.'''
    }
    {
      name: keymgr_o_cg
      desc: '''Covers the following conditions when scoreboard checks `keymgr_o` value:
            - whether secret2 partition is locked
            - whether `lc_seed_hw_rd_en_i` is On
            '''
    }
  % if any(item["name"] == "FIELD_ENTROPY" for part in otp_mmap["partitions"] for item in part["items"]):
    {
      name: keymgr_field_entropy_o_cg
      desc: '''Covers whether the partition holding FIELD_ENTROPY is locked when scoreboard
            checks the `keymgr_field_entropy_o` value, crossed with
            whether `lc_seed_hw_rd_en_i` is On.
            '''
    }
  % endif
  % if any(item["name"] == "SECONDARY_ROOT_KEY_SHARE0" for part in otp_mmap["partitions"] for item in part["items"]):
    {
      name: keymgr_secondary_root_key_o_cg
      desc: '''Covers the following conditions when scoreboard checks the
            `keymgr_secondary_root_key_o` value:
            - whether the partition holding SECONDARY_ROOT_KEY_SHARE0/1 is locked
            - whether `lc_seed_hw_rd_en_i` is On
            '''
    }
  % endif
    {
      name: req_dai_access_after_alert_cg
      desc: '''Covers if sequence issued various DAI requests after any fatal alert is
            triggered.'''
    }
    {
      name: issue_checks_after_alert_cg
      desc: '''Covers if sequence issued various OTP_CTRL's background checks after any fatal alert
            is triggered.'''
    }
    {
      name: csr_rd_after_alert_cg
      desc: '''Covers if the following CSRs are being read and the value is checked in scoreboard
            after any fatal alert is triggered:
            - unbuffered partitions' digest CSRs
            - HW partition's digest CSRs
            - secrets partitions' digest CSRs
            - direct_access read data CSRs
            - status CSR
            - error_code CSR
            '''
    }
    {
      name: dai_err_code_cg
      desc: '''Covers all applicable error codes in DAI, and cross each error code with all
               7 partitions.'''
    }
    {
      name: lci_err_code_cg
      desc: '''Covers all applicable error codes in LCI.'''
    }
    {
      name: unbuf_err_code_cg
      desc: '''This is an array of covergroups to cover all applicable error codes in three
            unbuffered partitions.'''
    }
    {
      name: buf_err_code_cg
      desc: '''This is an array of covergroups to cover all applicable error codes in five
            buffered partitions.'''
    }
    {
      name: unbuf_access_lock_cg_wrap_cg
      desc: '''This is an array of covergroups to cover lock conditions below in three
            unbuffered partitions:
            - the partition is write-locked
            - the partition is read-locked
            - the current operation type
            Then cross the three coverpoints.'''
    }
    {
      name: dai_access_secret2_cg
      desc: '''Covers whether `lc_creator_seed_sw_rw_en` is On during any DAI accesses.'''
    }
    {
      name: status_csr_cg
      desc: '''Covers the value of every bit in `status` CSR.'''
    }
    // The following covergroups are implemented in `otp_ctrl_cov_if.sv`.
    {
      name: lc_esc_en_condition_cg
      desc: '''Covers the following conditions when `lc_escalation_en` is On:
            - whether any key requests is in progress
            - whether LC program request is in progress
            - whether DAI interface is busy
            '''
    }
  % if enable_nvm_key:
    {
      name: nvm_data_req_condition_cg
      desc: '''Covers the following conditions when `lc_escalation_en` is On:
            - whether any key requests is in progress
            - whether DAI interface is busy
            - whether lc_esc_en is On
            '''
    }
    {
      name: nvm_addr_req_condition_cg
      desc: '''Covers the following conditions when `lc_escalation_en` is On:
            - whether any key requests is in progress
            - whether DAI interface is busy
            - whether lc_esc_en is On
            '''
    }
  % endif
    {
      name: sram_0_req_condition_cg
      desc: '''Covers the following conditions when `lc_escalation_en` is On:
            - whether any key requests is in progress
            - whether DAI interface is busy
            - whether lc_esc_en is On
            '''
    }
    {
      name: sram_1_req_condition_cg
      desc: '''Covers the following conditions when `lc_escalation_en` is On:
            - whether any key requests is in progress
            - whether DAI interface is busy
            - whether lc_esc_en is On
            '''
    }
    {
      name: otbn_req_condition_cg
      desc: '''Covers the following conditions when `lc_escalation_en` is On:
            - whether any key requests is in progress
            - whether DAI interface is busy
            - whether lc_esc_en is On
            '''
    }
    {
      name: lc_prog_req_condition_cg
      desc: '''Covers the following conditions when `lc_escalation_en` is On:
            - whether any key requests is in progress
            - whether DAI interface is busy
            - whether lc_esc_en is On
            '''
    }
    {
      name: dai_zeroize_cg
      desc: '''Covers DAI `ZEROIZE` commands crossed with partition (each zeroizable
               partition and a non-zeroizable partition), word type (data, digest,
               zeroization marker), write-lock state, read-lock state, the preceding DAI
               command (`READ`, `WRITE`, `DIGEST`, `ZEROIZE`, none since reset) and result
               (success, access error, macro error). Excluded: data, digest and marker word
               types on non-zeroizable partitions, and macro errors on rejected commands.'''
    }
    {
      name: dai_zeroize_count_cg
      desc: '''Covers the set-bit count returned by `ZEROIZE` (64, at least
               `ZeroizationValidBound` but below 64, below `ZeroizationValidBound`) crossed
               with whether the command is a first attempt or a retry, and the outcome of the
               retry.'''
    }
    {
      name: zeroize_marker_cg
      desc: '''Covers the set-bit count of the zeroization marker sampled at initialization
               for each zeroizable partition, with bins below, at and above
               `ZeroizationValidBound`, and the combination of zeroized partitions at
               initialization (none, each single partition, several, all).'''
    }
    {
      name: zeroize_check_cg
      desc: '''Covers integrity and consistency check executions for zeroizable partitions in
               each zeroization state: not zeroized, zeroized in the current power cycle,
               zeroized at initialization. Also covers a consistency check that is in progress,
               or requested at the same time, when the digest word of the same partition is
               zeroized. Excluded: consistency checks on partitions zeroized in the current
               power cycle, which must not occur.'''
    }
    {
      name: zeroize_interrupt_cg
      desc: '''Covers reset and `lc_escalate_en` assertion during a `ZEROIZE` command, crossed
               with the phase of the command (programming, read-back, response to the DAI) and
               the word type (data, digest, zeroization marker).'''
    }
    {
      name: zeroize_lc_overlap_cg
      desc: '''Covers a `ZEROIZE` command overlapping a life cycle programming request: the
               zeroization in progress when the request arrives, the request in progress when
               the zeroization is issued, and both requested at the same time.'''
    }
  ]
}
