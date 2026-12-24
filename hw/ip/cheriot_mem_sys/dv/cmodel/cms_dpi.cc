// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0
//
// cms_dpi.cc: the C interface of cms_core.h for SystemVerilog DPI
// (cms_cmodel_pkg.sv). One handle per model; every check returns its number of
// mismatches, and cms_last_messages() their text.

#include <string>

#include "cms_core.h"

namespace {
std::string g_msgs;
cms::Model *M(void *h) { return static_cast<cms::Model *>(h); }
int done(void *h, int n) {
  if (n) {
    g_msgs.clear();
    for (const std::string &s : M(h)->messages())
      g_msgs += s + "\n";
  }
  M(h)->clear_messages();
  return n;
}
}  // namespace

extern "C" {

// map: 0 Earl Grey, 1 the feature tests' small map (build mode cms_map).
void *cms_new(int map) {
  return new cms::Model(map ? cms::Map::cms_small() : cms::Map::earlgrey());
}
unsigned cms_cov_get(void *h, int field, unsigned addr) {
  return M(h)->coverage(static_cast<cms::Model::CovField>(field), addr);
}
void cms_free(void *h) { delete M(h); }
void cms_reset(void *h) { M(h)->reset(); }
void cms_dut_reset(void *h) { M(h)->dut_reset(); }
void cms_open_tag(void *h, unsigned addr) { M(h)->open_tag(addr); }
void cms_open_core_fault(void *h, unsigned addr, int write) {
  M(h)->open_core_fault(addr, write);
}
void cms_open_bitmap_write(void *h, unsigned off, unsigned data) {
  M(h)->open_bitmap_write(off, data);
}
int cms_sweep_may_access_meta(void *h, unsigned off) {
  return M(h)->sweep_may_access_meta(off);
}
void cms_sweep_meta_fault(void *h, unsigned off, int optional) {
  M(h)->sweep_meta_fault(off, optional);
}
int cms_csr_read_allowed(void *h, unsigned off, unsigned data) {
  return M(h)->csr_read_allowed(off, data);
}
void cms_set_mode(void *h, int ena) { M(h)->set_mode(uint8_t(ena)); }

void cms_backdoor_data(void *h, unsigned addr, unsigned word) {
  M(h)->backdoor_data(addr, word);
}
void cms_backdoor_tag(void *h, unsigned addr, int tag) {
  M(h)->backdoor_tag(addr, tag);
}
void cms_backdoor_revbm(void *h, unsigned word_idx, unsigned v) {
  M(h)->backdoor_revbm(word_idx, v);
}

int cms_core(void *h, int op, unsigned addr, int size, int mask, unsigned wdata,
             int tag, int ena, int host_err, int meta_err, int err,
             unsigned rdata, int rtag) {
  cms::CoreTxn t{};
  t.op = uint8_t(op);
  t.addr = addr;
  t.size = uint8_t(size);
  t.mask = uint8_t(mask);
  t.wdata = wdata;
  t.tag = tag;
  t.ena = uint8_t(ena);
  t.host_err = host_err;
  t.meta_err = meta_err;
  t.err = err;
  t.rdata = rdata;
  t.rtag = rtag;
  return done(h, M(h)->core(t));
}

// ---- The reference model's interface: predict a response from a request, then
// update ----

static cms::CoreReq core_req(int op, unsigned addr, int size, int mask,
                             unsigned wdata, int tag, int ena, int host_err,
                             int meta_err, int bad_integrity) {
  return cms::CoreReq{uint8_t(op),        addr,           uint8_t(size),
                      uint8_t(mask),      wdata,          bool(tag),
                      uint8_t(ena),       bool(host_err), bool(meta_err),
                      bool(bad_integrity)};
}

void cms_predict_core(void *h, int op, unsigned addr, int size, int mask,
                      unsigned wdata, int tag, int ena, int host_err,
                      int meta_err, int bad_integrity, int *err,
                      unsigned *rdata, unsigned *rdata_care, int *rtag_set) {
  cms::CoreExp e =
      M(h)->predict_core(core_req(op, addr, size, mask, wdata, tag, ena,
                                  host_err, meta_err, bad_integrity));
  *err = e.err;
  *rdata = e.rdata;
  *rdata_care = e.rdata_care;
  *rtag_set = e.rtag;
}

// Compare relations between responses without feeding observed tags into
// predicted memory.
int cms_check_core_tag(void *h, int op, unsigned addr, int size, int mask,
                       unsigned wdata, int tag, int ena, int host_err,
                       int meta_err, int bad_integrity, int actual_err,
                       int actual_tag) {
  return done(
      h, M(h)->check_core_tag(core_req(op, addr, size, mask, wdata, tag, ena,
                                       host_err, meta_err, bad_integrity),
                              actual_err, actual_tag));
}

void cms_update_core(void *h, int op, unsigned addr, int size, int mask,
                     unsigned wdata, int tag, int ena, int host_err,
                     int meta_err, int bad_integrity) {
  if (meta_err == 2) {
    M(h)->update_core_possible_fault(core_req(op, addr, size, mask, wdata, tag,
                                              ena, host_err, 0, bad_integrity));
  } else {
    M(h)->update_core(core_req(op, addr, size, mask, wdata, tag, ena, host_err,
                               meta_err, bad_integrity));
  }
}

void cms_predict_bitmap(void *h, int op, unsigned off, int size, int mask,
                        int ena, int *err, unsigned *rdata,
                        unsigned *rdata_care) {
  cms::BitmapExp e = M(h)->predict_bitmap(uint8_t(op), off, uint8_t(size),
                                          uint8_t(mask), uint8_t(ena));
  *err = e.err;
  *rdata = e.rdata;
  *rdata_care = e.rdata_care;
}

void cms_update_bitmap(void *h, int op, unsigned off, int size, int mask,
                       unsigned wdata, int ena) {
  M(h)->update_bitmap(uint8_t(op), off, uint8_t(size), uint8_t(mask), wdata,
                      uint8_t(ena));
}

void cms_sync_sweep_end(void *h, unsigned off, unsigned rdata) {
  M(h)->sync_sweep_end(off, rdata);
}

void cms_predict_csr_read(void *h, unsigned off, unsigned *rdata,
                          unsigned *rdata_care) {
  cms::CsrExp e = M(h)->predict_csr_read(off);
  *rdata = e.rdata;
  *rdata_care = e.rdata_care;
}

void cms_update_csr_write(void *h, unsigned off, unsigned wdata) {
  M(h)->update_csr_write(off, wdata);
}
void cms_update_csr_read(void *h, unsigned off, unsigned rdata) {
  M(h)->update_csr_read(off, rdata);
}

int cms_fatal_expected(void *h) { return M(h)->fatal_expected(); }
int cms_alert_tests(void *h) { return int(M(h)->alert_tests()); }
void cms_raise_fatal(void *h) { M(h)->raise_fatal(); }

void cms_meta_word(void *h, unsigned off, unsigned *value, unsigned *care) {
  M(h)->meta_word(off, *value, *care);
}

// ---- The check-style interface: a complete transaction against the prediction
// ----

int cms_bitmap(void *h, int core_port, int op, unsigned off, int size, int mask,
               unsigned wdata, int ena, int err, unsigned rdata) {
  return done(h, M(h)->bitmap(core_port, uint8_t(op), off, uint8_t(size),
                              uint8_t(mask), wdata, uint8_t(ena), err, rdata));
}

int cms_csr(void *h, int write, unsigned off, unsigned wdata, unsigned rdata) {
  return done(h, M(h)->csr(write, off, wdata, rdata));
}

void cms_sweep_read_error(void *h, unsigned addr) {
  M(h)->sweep_read_error(addr);
}
void cms_sweep_fault(void *h, int on_bitmap_lookup, unsigned addr) {
  M(h)->sweep_fault(on_bitmap_lookup, addr);
}
void cms_sweep_lookup_fault(void *h, unsigned word_off) {
  M(h)->sweep_lookup_fault(word_off);
}
void cms_sweep_tag_fault(void *h, unsigned word_off) {
  M(h)->sweep_tag_fault(word_off);
}
void cms_sweep_end(void *h) { M(h)->sweep_end(); }
void cms_sweep_keep(void *h, unsigned addr) { M(h)->sweep_keep(addr); }
void cms_sweep_revoke(void *h, unsigned addr) { M(h)->sweep_revoke(addr); }
void cms_sweep_dont_care(void *h, unsigned addr) {
  M(h)->sweep_dont_care(addr);
}
void cms_sweep_error(void *h, int alert) { M(h)->sweep_error(alert); }
int cms_sweep_active(void *h) { return M(h)->sweep_active(); }
unsigned cms_sweep_reads(void *h) { return M(h)->sweep_reads(); }
int cms_sweep_reads_word(void *h, unsigned addr) {
  return M(h)->sweep_reads_word(addr);
}

int cms_intr_pins_allowed(void *h) { return int(M(h)->intr_pins_allowed()); }
int cms_observe_intr_pin(void *h, unsigned off, int pin) {
  return M(h)->observe_intr_pin(off, pin != 0);
}
int cms_alerts_expected(void *h) { return int(M(h)->alerts_expected()); }
// The tag the model allows at addr: 1 only 0, 2 only 1, 3 either.
int cms_tag(void *h, unsigned addr) { return M(h)->tag(addr); }
int cms_check_meta_word(void *h, unsigned off, unsigned actual) {
  return done(h, M(h)->check_meta_word(off, actual));
}
unsigned cms_meta_top(void *h) { return M(h)->map().meta_top_off(); }

const char *cms_last_messages() { return g_msgs.c_str(); }

}  // extern "C"
