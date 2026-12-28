// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

// UVM HDL access for Verilator through VPI on public signals.
// Force and release need a forceable signal and report an error otherwise.
#include <stdio.h>
#include <string.h>

#ifndef UVM_HDL_MAX_WIDTH
#define UVM_HDL_MAX_WIDTH 1024
#endif
#define UVM_HDL_VLT_WORDS ((UVM_HDL_MAX_WIDTH + 31) / 32)

static vpiHandle uvm_hdl_vlt_handle(const char *path, int report) {
  vpiHandle r = vpi_handle_by_name((PLI_BYTE8 *)path, 0);
  if (r == 0 && report) {
    vpi_printf(
        (PLI_BYTE8 *)"UVM_ERROR: uvm_hdl: unable to locate hdl path (%s)\n",
        path);
    vpi_printf(
        (PLI_BYTE8
             *)" Either the name is incorrect, or the signal is not public\n");
  }
  return r;
}

static int uvm_hdl_vlt_error(const char *what, const char *path) {
  s_vpi_error_info info;
  if (!vpi_chk_error(&info))
    return 0;
  vpi_printf((PLI_BYTE8 *)"UVM_ERROR: uvm_hdl: %s failed on %s: %s\n", what,
             path, info.message);
  return 1;
}

// The handle of a signal of at most UVM_HDL_MAX_WIDTH bits, or 0.
static vpiHandle uvm_hdl_vlt_sized_handle(const char *path, int *size) {
  vpiHandle r = uvm_hdl_vlt_handle(path, 1);
  if (r == 0)
    return 0;
  *size = vpi_get(vpiSize, r);
  if (*size > 0 && *size <= UVM_HDL_MAX_WIDTH)
    return r;
  vpi_printf(
      (PLI_BYTE8
           *)"UVM_ERROR: uvm_hdl: %s is %d bits, beyond UVM_HDL_MAX_WIDTH %d\n",
      path, *size, UVM_HDL_MAX_WIDTH);
  vpi_release_handle(r);
  return 0;
}

static int uvm_hdl_vlt_get(char *path, p_vpi_vecval value) {
  s_vpi_value v;
  int i, size, words;
  vpiHandle r = uvm_hdl_vlt_sized_handle(path, &size);
  if (r == 0)
    return 0;
  v.format = vpiVectorVal;
  vpi_get_value(r, &v);
  if (uvm_hdl_vlt_error("read", path)) {
    vpi_release_handle(r);
    return 0;
  }
  words = (size + 31) / 32;
  for (i = 0; i < UVM_HDL_VLT_WORDS; i++) {
    value[i].aval = i < words ? v.value.vector[i].aval : 0;
    value[i].bval = i < words ? v.value.vector[i].bval : 0;
  }
  if (size % 32) {
    value[words - 1].aval &= (1u << (size % 32)) - 1;
    value[words - 1].bval &= (1u << (size % 32)) - 1;
  }
  vpi_release_handle(r);
  return 1;
}

static int uvm_hdl_vlt_put(char *path, p_vpi_vecval value, PLI_INT32 flag) {
  s_vpi_value v;
  s_vpi_time t;
  int size;
  vpiHandle r = uvm_hdl_vlt_sized_handle(path, &size);
  if (r == 0)
    return 0;
  t.type = vpiSimTime;
  t.high = 0;
  t.low = 0;
  t.real = 0.0;
  v.format = vpiVectorVal;
  v.value.vector = value;
  vpi_put_value(r, &v, &t, flag);
  if (uvm_hdl_vlt_error(flag == vpiForceFlag     ? "force"
                        : flag == vpiReleaseFlag ? "release"
                                                 : "deposit",
                        path)) {
    vpi_release_handle(r);
    return 0;
  }
  vpi_release_handle(r);
  return 1;
}

int uvm_hdl_check_path(char *path) {
  vpiHandle r = uvm_hdl_vlt_handle(path, 0);
  if (r == 0)
    return 0;
  vpi_release_handle(r);
  return 1;
}

int uvm_hdl_read(char *path, p_vpi_vecval value) {
  return uvm_hdl_vlt_get(path, value);
}

int uvm_hdl_deposit(char *path, p_vpi_vecval value) {
  return uvm_hdl_vlt_put(path, value, vpiNoDelay);
}

int uvm_hdl_force(char *path, p_vpi_vecval value) {
  return uvm_hdl_vlt_put(path, value, vpiForceFlag);
}

int uvm_hdl_release_and_read(char *path, p_vpi_vecval value) {
  if (!uvm_hdl_vlt_put(path, value, vpiReleaseFlag))
    return 0;
  return uvm_hdl_vlt_get(path, value);
}

int uvm_hdl_release(char *path) {
  s_vpi_vecval value[UVM_HDL_VLT_WORDS];
  memset(value, 0, sizeof(value));
  return uvm_hdl_vlt_put(path, value, vpiReleaseFlag);
}
