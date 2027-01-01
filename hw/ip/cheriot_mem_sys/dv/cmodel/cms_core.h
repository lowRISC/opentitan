// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0
//
// cms_core.h: a reference model of the CHERIoT memory subsystem (OpenTitan
// cheriot_mem_sys) for its testbenches: the OpenTitan UVM bench (through
// cms_dpi.cc and cms_cmodel_pkg.sv), the cms bench (cheriot-mem-ss) and the EG2
// system model.
//
// Written from the documents, never from the RTL
// (cheriot_mem_sys_verification_spec.md, "Operating principles"):
//   [ToO]   hw/ip/cheriot_mem_sys/doc/theory_of_operation.md
//   [PG]    doc/programmers_guide.md      [REGS] doc/registers.md,
//   data/cheriot_mem_sys.hjson [ISA]   CHERIoT ISA v1.0 (capability encoding,
//   sealing) REQ_*   the detailed requirements of the subsystem's verification
//   specification; where the
//           documents are silent the model follows a reading, which the comment
//           names (Q2, ...)
//
// The model is self-contained: it never takes a value from the DUT. For each
// request a monitor observes, predict_*() gives the response the documents
// allow (an error, data in the bits the model is sure of, the allowed tag
// values) and update_*() advances the model's state; the bench's scoreboard
// compares. Where a race leaves an outcome open (a sweep and a core store to
// the same capability, the bitmap changed during a sweep), a tag is a set of
// allowed values (TagSet). The model has no clock: it learns that a sweep has
// ended as software does, from a register read (sync_sweep_end). A separate
// relational checker remembers observed tags solely to check stable repeated
// reads and sticky W0/W1 equality; it never resolves a tag in the predicted
// state. The check-style calls (core(), bitmap(), csr()) predict, compare and
// update in one call, for the cms bench.
//
// Not modelled (the RTL does not implement them; the bench's known gaps): the
// MUBI-encoded tag sideband (REQ_CMS_01) and the lockstep copy (REQ_CMS_02).
// Cycle timing (REQ_CMS_07, the "add no cycle" rows) is the bench's to check,
// not this transaction-level model's.

#ifndef OPENTITAN_HW_IP_CHERIOT_MEM_SYS_DV_CMODEL_CMS_CORE_H_
#define OPENTITAN_HW_IP_CHERIOT_MEM_SYS_DV_CMODEL_CMS_CORE_H_

#include <cstdint>
#include <cstdio>
#include <map>
#include <set>
#include <string>
#include <vector>

#include "cms_cap.h"
#include "cms_types.h"

namespace cms {

class Model {
 public:
  explicit Model(const Map &m = Map::earlgrey()) : m_(m) { reset(); }

  void reset() {
    tags_.clear();
    observed_tags_.clear();
    observed_capture_known_ = false;
    data_.clear();
    revbm_.assign(m_.revbm_bytes() / 4, 0);
    revbm_open_.assign(revbm_.size(), 0);
    intr_enable_ = false;
    intr_ = kIdle0;
    alert_test_regwen_ = true;
    shadow_staged_[0] = shadow_staged_[1] = shadow_update_err_ = false;
    base_ = num_ = 0;
    start_err_ = sweep_err_ = sweep_err_open_ = sweep_err_clr_ = false;
    epoch_ = 0;
    epochs_ = {0};
    optional_sweep_fault_ = false;
    active_ = false;
    wtrc_open_ = false;
    captured_known_ = true;
    captured_ = false;
    alerts_ = 0;
    alert_tests_ = 0;
    fatal_ = false;
    msgs_.clear();
  }

  // A tag the bench cannot know (a write in flight at a reset may or may not
  // have reached the meta SRAM): either value. Observations constrain
  // consistency across reads, not this state.
  void open_tag(uint32_t addr) {
    if (m_.tagged(addr))
      set_tag(m_.granule(addr), kTagAny);
  }

  // The external ports cannot identify which overlapping request received a
  // meta fault. Join its allowed tag/capture outcomes without choosing a branch
  // from a DUT response.
  void open_core_fault(uint32_t addr, bool write) {
    if (write)
      open_tag(addr);
    else
      captured_known_ = observed_capture_known_ = false;
  }
  void open_bitmap_write(uint32_t off, uint32_t wdata) {
    if (off >= m_.revbm_bytes() || (off & 3))
      return;
    uint32_t w = off / 4;
    revbm_open_[w] |= revbm_[w] ^ wdata;
    if (active_)
      revbm_changed_[w] |= revbm_open_[w];
  }

  // ---- What the bench sets up by backdoor, or the model learns from writes it
  // sees ----
  void backdoor_data(uint32_t addr, uint32_t word) { data_[addr & ~3u] = word; }
  void backdoor_tag(uint32_t addr, bool t) {
    if (m_.tagged(addr))
      set_tag(m_.granule(addr), tag_exact(t));
  }
  void backdoor_revbm(uint32_t word_idx, uint32_t v) {
    if (word_idx < revbm_.size()) {
      revbm_[word_idx] = v;
      revbm_open_[word_idx] = 0;
    }
  }

  // ---- Observable state ----
  // The pin values the histories allow: bit 0 for low, bit 1 for high
  // (REQ_TBRE_31).
  unsigned intr_pins_allowed() const {
    return intr_enable_ ? intr_states() : 1u;
  }
  // The pin as it was when a register read took its value: false if no history
  // allows it. The pin is INTR_STATE & INTR_ENABLE, so with the interrupt
  // enabled it tells INTR_STATE.
  bool observe_intr_pin(bool pin) {
    if (!(intr_pins_allowed() >> pin & 1))
      return false;
    if (intr_enable_)
      intr_ = closed() & (pin ? kRunning1 | kIdle1 : kRunning0 | kIdle0);
    return true;
  }
  bool sweep_active() const { return active_; }
  unsigned alerts_expected() const { return alerts_; }
  // fatal_fault: latched by a fault until reset. ALERT_TEST: one alert per
  // write that raises it.
  bool fatal_expected() const { return fatal_; }
  unsigned alert_tests() const { return alert_tests_; }
  // A fault the bench observed on one of the subsystem's inputs that the
  // documents say raises fatal_fault ([ToO] "Error Handling").
  void raise_fatal() {
    alerts_++;
    fatal_ = true;
  }
  TagSet tag(uint32_t addr) const {
    return m_.tagged(addr) ? tag_of(m_.granule(addr)) : kTag0;
  }
  // A whole meta SRAM word as the model expects it, and which bits it is sure
  // of.
  void meta_word(uint32_t off, uint32_t &value, uint32_t &care) const {
    value = 0;
    care = 0xffffffff;
    if (off < m_.revbm_bytes()) {
      value = revbm_[off / 4];
      care = ~revbm_open_[off / 4];
      return;
    }
    if (off >= m_.meta_top_off()) {
      care = 0;
      return;
    }
    bool sram = off >= m_.sram_tag_off();
    uint32_t first = sram ? (off - m_.sram_tag_off()) * 8
                          : m_.sram_caps() + (off - m_.nvm_tag_off()) * 8;
    for (unsigned b = 0; b < 32; b++) {
      TagSet t = tag_of(first + b);
      if (t == kTag1)
        value |= 1u << b;
      else if (t == kTagAny)
        care &= ~(1u << b);
    }
  }
  int check_meta_word(uint32_t off, uint32_t actual) {
    uint32_t v, c;
    meta_word(off, v, c);
    if ((actual & c) == (v & c))
      return 0;
    char s[120];
    std::snprintf(s, sizeof s,
                  "meta word 0x%04x: 0x%08x, expected 0x%08x (care 0x%08x)",
                  off, actual, v, c);
    fail(s);
    return 1;
  }
  const std::vector<std::string> &messages() const { return msgs_; }
  void clear_messages() { msgs_.clear(); }
  int mismatches() const { return n_; }
  const Map &map() const { return m_; }

 private:
  uint32_t sweep_caps() const {
    uint32_t top = m_.in_sram(base_) ? m_.sram_top
                                     : m_.nvm_top;  // ends at its region's top
    uint64_t room = (top - base_) / 8;
    return uint32_t(num_ < room ? num_ : room);
  }
  bool in_sweep(uint32_t g) const {
    uint32_t first = m_.granule(base_);
    return g >= first && g < first + sweep_caps();
  }
  TagSet tag_of(uint32_t g) const {
    auto it = tags_.find(g);
    return it == tags_.end() ? kTag0 : it->second;  // the meta SRAM starts at 0
  }
  void set_tag(uint32_t g, TagSet s) {
    tags_[g] = s;
    observed_tags_.erase(
        g);  // an independently modelled mutation starts a new stable interval
  }
  uint32_t get_data(uint32_t a) const {
    auto it = data_.find(a & ~3u);
    return it == data_.end() ? 0 : it->second;
  }
  void put_data(uint32_t a, uint32_t d, uint8_t mask) {
    uint32_t w = get_data(a), m = 0;
    for (int b = 0; b < 4; b++)
      if (mask >> b & 1)
        m |= 0xffu << (8 * b);
    data_[a & ~3u] = (w & ~m) | (d & m);
  }
  void fail(const std::string &s) {
    n_++;
    msgs_.push_back(s);
  }

  Map m_;
  uint8_t mode_ = kMuBi4True;
  std::map<uint32_t, TagSet> tags_;
  // Comparison witnesses only; never consulted by predict_core, update_core or
  // tag_of.
  std::map<uint32_t, bool> observed_tags_;
  bool observed_capture_known_ = false, observed_capture_ = false;
  std::map<uint32_t, uint32_t> data_;
  std::vector<uint32_t> revbm_, revbm_open_;
  bool intr_enable_, alert_test_regwen_;
  // INTR_STATE as the histories the public observations still allow, one bit
  // each for: engine running or finished, times INTR_STATE 0 or 1. While a
  // sweep runs the engine may finish at any point, setting INTR_STATE; reads,
  // writes and the sweep end drop the histories they contradict.
  enum : uint8_t {
    kRunning0 = 1,
    kRunning1 = 2,
    kIdle0 = 4,
    kIdle1 = 8,
    kRunning = kRunning0 | kRunning1,
    kFinished = kIdle0 | kIdle1
  };
  uint8_t intr_ = kIdle0;
  // The histories with the engine finishing now added (it finishes once per
  // sweep).
  uint8_t closed() const { return intr_ & kRunning ? intr_ | kIdle1 : intr_; }
  static uint8_t set_state(uint8_t h, bool v) {
    return (h & kRunning ? (v ? kRunning1 : kRunning0) : 0) |
           (h & kFinished ? (v ? kIdle1 : kIdle0) : 0);
  }
  // The INTR_STATE values possible now: bit 0 for 0, bit 1 for 1.
  unsigned intr_states() const {
    uint8_t h = closed();
    return (h & (kRunning0 | kIdle0) ? 1u : 0u) |
           (h & (kRunning1 | kIdle1) ? 2u : 0u);
  }
  // The shadowed BASE_ADDR (0) and NUM_CAPS (1): a first write waiting for its
  // second.
  bool shadow_staged_[2] = {false, false}, shadow_update_err_ = false;
  uint32_t shadow_stage_[2] = {0, 0};
  uint32_t base_, num_, epoch_;
  std::set<uint32_t> epochs_;
  bool optional_sweep_fault_ = false;
  bool start_err_, sweep_err_, sweep_err_now_ = false, active_;
  bool sweep_err_open_ = false,
       sweep_err_clr_ = false;  // sweep_err not known; cleared mid-sweep
  std::set<uint32_t> watched_, skipped_, forced_revoke_;
  std::map<uint32_t, uint32_t> revbm_changed_;
  std::set<uint32_t> dont_care_;
  bool wtrc_open_, wtrc_w0_ok_ = false;
  uint32_t wtrc_g_ = 0;
  bool captured_known_ = true,
       captured_ = false;  // the tag filter's sticky tag
  unsigned alerts_, alert_tests_ = 0;
  bool fatal_ = false;
  int n_ = 0;
  std::vector<std::string> msgs_;
};

}  // namespace cms

#endif  // OPENTITAN_HW_IP_CHERIOT_MEM_SYS_DV_CMODEL_CMS_CORE_H_
