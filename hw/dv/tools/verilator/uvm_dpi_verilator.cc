// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

// UVM 2020's uvm_dpi.cc for Verilator: its HDL access goes through
// uvm_hdl_verilator.c.
#ifdef __cplusplus
extern "C" {
#endif

#include <stdlib.h>

#include "uvm_dpi.h"

int uvm_hdl_check_path(char *path);
int uvm_hdl_read(char *path, p_vpi_vecval value);
int uvm_hdl_deposit(char *path, p_vpi_vecval value);
int uvm_hdl_force(char *path, p_vpi_vecval value);
int uvm_hdl_release_and_read(char *path, p_vpi_vecval value);
int uvm_hdl_release(char *path);
void push_data(int lvl, char *entry, int cmd);
void walk_level(int lvl, int argc, char **argv, int cmd);
const char *uvm_dpi_get_next_arg_c(int init);
extern char *uvm_dpi_get_tool_name_c();
extern char *uvm_dpi_get_tool_version_c();
extern char *uvm_re_buffer();
extern const char *uvm_re_deglobbed(const char *glob,
                                    unsigned char with_brackets);
extern void uvm_re_free(regex_t *handle);
extern regex_t *uvm_re_comp(const char *re, unsigned char deglob);
extern int uvm_re_exec(regex_t *rexp, const char *str);
extern regex_t *uvm_re_compexec(const char *re, const char *str,
                                unsigned char deglob, int *exec_ret);

// These are sources, in the order of UVM's uvm_dpi.cc.
// clang-format off
#include "uvm_common.c"
#include "uvm_regex.cc"
#include "uvm_hdl_verilator.c"
#include "uvm_svcmd_dpi.c"
#include "uvm_hdl_polling.c"
// clang-format on

#ifdef __cplusplus
}
#endif
