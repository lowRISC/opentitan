// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

// This virtual sequence triggers OTP macro and check fatal errors by backdoor injecting ECC errors
// and read back the injected error via DAI interface.
// Because these fatal alert in OTP immediately will send the error information to LC_CTRL and turn
// off CPU, this sequence will check alerts via backdoor probing.

class chip_sw_otp_ctrl_escalation_vseq extends chip_sw_base_vseq;
  `uvm_object_utils(chip_sw_otp_ctrl_escalation_vseq)

  `uvm_object_new

  virtual task body();
    bit [TL_AW-1:0] hw_cfg_addr = otp_ctrl_reg_pkg::HwCfg0Offset;
    row_data_t      val;
    bit [7:0] sw_alert_num[];
    int unsigned otp_first_byte, otp_last_byte;

    super.body();

    // Disable scoreboard tl error checks since we will trigger faults which cannot be predicted.
    cfg.set_en_scb_tl_err_chk(0);

    // Let SW know the expected alert.
    sw_alert_num = {TopEarlgreyAlertIdOtpCtrlFatalMacroError};
    sw_symbol_backdoor_overwrite("kExpectedAlertNumber", sw_alert_num);

    `DV_WAIT(cfg.sw_logger_vif.printed_log == "Ready for fault injection",
             "Timeout waiting for fault injection request.")

    // inject_errors() flips bits in the 64-bit chunk that holds hw_cfg_addr or in its integrity
    // byte. Restoring the saved row undoes both, as write() also recomputes the integrity byte.
    val = cfg.mem_bkdr_util_h[Otp].read(hw_cfg_addr);

    // Inject 2 bits error in this hw_cfg_addr to trigger a ECC non-correctable error.
    // Wait until no OTP row read awaits its verification read.
    // The Otp backdoor spans the whole RRAM data array, with the OTP region at its tail.
    otp_first_byte = rram_ctrl_bkdr_util_pkg::rram_ctrl_otp_bkdr_util::OtpIntgByteOffset;
    otp_last_byte = cfg.mem_bkdr_util_h[Otp].get_size_bytes() - 1;
    wait_rram_rd_buf_rdy(.first_byte(otp_first_byte), .last_byte(otp_last_byte),
                         .timeout_ns(10_000));
    cfg.mem_bkdr_util_h[Otp].inject_errors(hw_cfg_addr, 2);


    `DV_WAIT(cfg.sw_logger_vif.printed_log == "OTP_CTRL error inject done",
             "Timeout waiting for OTP_CTRL error injection done.")
    // SW logs that after starting the DAI read, not after it completes.
    `DV_WAIT(cfg.sw_test_status_vif.sw_test_status == SwTestStatusUnderReset,
             "Timeout waiting for the escalation reset to start.")

    // TODO: backdoor check if alerts are firing.

    // Backdoor write back the original value so the chip can reboot successfully.
    cfg.mem_bkdr_util_h[Otp].write(hw_cfg_addr, val);

  endtask

endclass
