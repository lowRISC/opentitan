// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

// Specialization of the `mem_bkdr_util` class for RRAM memory

class rram_ctrl_bkdr_util extends mem_bkdr_util;

  // Initialize the class instance.
  //
  // All arguments are forwarded unmodified to `mem_bkdr_util::new()`
  //
  //   name                    UVM object instance name.
  //   path                    Hierarchical HDL path to the memory.
  //   depth                   The number of memory rows.
  //   n_bits                  The total size of the memory in bits.
  //   err_detection_scheme    The error detection scheme implemented for the memory.
  //                           rram_macro's two inline Hamming(72,64) codes are not one of
  //                           mem_bkdr_util's generic subword-ECC schemes, because they don't sit
  //                           next to their own subword's data, so they're handled explicitly by
  //                           this class's own `read()`/`write()` below instead.
  //                           This class only supports `ErrDetectionNone` here (checked below).
  //   row_adapter             Adapter to access the internal row of a memory, for integrators
  //                           with a custom memory architecture. Not used.
  //   num_prince_rounds_half  The number of PRINCE half-rounds. Not used.
  //   extra_bits_per_subword  The width of any additional metadata that is not captured in the
  //                           secded package. Not used.
  //   system_base_addr        Base address of the memory.
  function new(string name = "", string path, int unsigned depth,
               longint unsigned n_bits, err_detection_e err_detection_scheme,
               mem_bkdr_util_row_adapter row_adapter = null,
               int num_prince_rounds_half = 3,
               int extra_bits_per_subword = 0, int unsigned system_base_addr = 0);

    super.new(name, path, depth, n_bits, err_detection_scheme, row_adapter,
              num_prince_rounds_half, extra_bits_per_subword, system_base_addr);

    // ECC is handled explicitly by this class's own read()/write() below, not via a generic
    // mem_bkdr_util ECC scheme.
    `DV_CHECK_EQ_FATAL(err_detection_scheme, mem_bkdr_util_pkg::ErrDetectionNone)

    // Re-derive the fields `mem_bkdr_util::new()` computed from `n_bits`/`depth`, based on the
    // 128-bit logical word size instead of the physical 144-bit row width (`EmulFullRowWidth`).
    // Other inherited methods (e.g. the read8/16/32/64 and write8/16/32/64 helpers) use them
    // directly, and `write()` only ever consumes `data[EmulDataWidth-1:0]`.
    this.width                 = EmulDataWidth;
    this.data_width            = EmulDataWidth;
    this.bytes_per_word        = EmulDataWidth / 8;
    this.addr_lsb              = $clog2(this.bytes_per_word);
    this.byte_addr_width       = this.addr_width + this.addr_lsb;
    this.size_bytes            = this.depth * this.bytes_per_word;
    this.addr_range.start_addr = system_base_addr;
    this.addr_range.end_addr   = system_base_addr + this.size_bytes - 1;
  endfunction

  // Encodes `data`'s low 128 bits and backdoor-deposits the resulting row directly.
  virtual function void write(bit [bus_params_pkg::BUS_AW-1:0] addr, row_data_t data);
    if (!check_addr_valid(addr)) return;
    rram_row_write($sformatf("%0s[%0d]", get_full_path(0), addr >> this.addr_lsb),
                   data[EmulDataWidth-1:0]);
  endfunction

  // Backdoor-reads the physical row directly and returns only the 128 data bits.
  //
  // Does not run the ECC decoder (see the class comment above).
  // This reads back whatever data bits are stored, without detecting or correcting errors in the
  // codeword.
  virtual function row_data_t read(bit [bus_params_pkg::BUS_AW-1:0] addr);
    if (!check_addr_valid(addr)) return 'x;
    return row_data_t'(rram_row_read($sformatf("%0s[%0d]", get_full_path(0),
                                                addr >> this.addr_lsb)));
  endfunction

  // Injects `inject_num_errors` bit flips into the physical 144-bit row, covering both data and ECC
  // check bits.
  virtual function void inject_errors(bit [bus_params_pkg::BUS_AW-1:0] addr,
                                      uint32_t inject_num_errors);
    bit [EmulFullRowWidth-1:0] err_mask;
    string                     row_path;
    if (!check_addr_valid(addr)) return;
    `DV_CHECK_LE_FATAL(inject_num_errors, EmulFullRowWidth)
    `DV_CHECK_STD_RANDOMIZE_WITH_FATAL(err_mask, $countones(err_mask) == inject_num_errors;)
    row_path = $sformatf("%0s[%0d]", get_full_path(0), addr >> this.addr_lsb);
    rram_row_flip_bits(row_path, err_mask);
    `uvm_info(`gfn, $sformatf("Addr: %0h, backdoor inject error_mask: %0h", addr, err_mask),
              UVM_HIGH)
  endfunction

  // Randomize the memory
  virtual function void randomize_mem();
    `uvm_info(`gfn, "Randomizing rram mem contents", UVM_LOW)
    for (int i = 0; i < depth; i++) begin
      uvm_hdl_data_t data;
      `DV_CHECK_STD_RANDOMIZE_FATAL(data, "Randomization failed!", path)
      write(i * bytes_per_word, data);
    end
  endfunction

endclass
