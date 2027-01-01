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

  // ---- The core data port: the tag filter, the WTRC, the mode ([ToO] "Tag
  // Filter", "WTRC") ----
  //
  // predict_core: the response the documents allow for a request, from the
  // model's own state. update_core: the model's state after the access, again
  // from its own state alone. Where the documents leave an outcome open (a race
  // with a sweep), the model keeps both values allowed; it never takes a value
  // from the DUT.
  CoreExp predict_core(const CoreReq &r) const {
    CoreExp e{};
    bool wr = r.op != kGet, cheriot = r.ena == kMuBi4True,
         tagged = m_.tagged(r.addr);
    bool lookup = cheriot && tagged &&
                  (wr || (r.tag && (r.addr & 7) == 0));  // REQ_TF_02-04
    bool nvm_cap =
        wr && cheriot && m_.in_nvm(r.addr) && r.tag;  // REQ_WTRC: to the NVM
    uint32_t g = tagged ? m_.granule(r.addr) : 0;

    // The error: the host's answer, or the tag answer's (REQ_TF_12a, 12b); for
    // a capability store to the NVM, the WTRC's verdict (REQ_WTRC_04, 07, 08,
    // 10).
    e.err = r.host_err || (lookup && r.meta_err);
    if (nvm_cap)
      e.err = !wtrc_step(r, g).ok || r.meta_err;
    // A write's answer is untagged (REQ_TF_11a). A failed read's data and tag
    // are not documented.
    if (wr) {
      e.rtag = kTag0;
      return e;
    }
    if (e.err) {
      e.rtag = kTagAny;
      return e;
    }

    // A read: the host's data, unchanged (REQ_TF_07).
    e.rdata = get_data(r.addr);
    for (int b = 0; b < 4; b++)
      if (r.mask >> b & 1)
        e.rdata_care |= 0xffu << (8 * b);
    // The tag of a read (REQ_TF_08 to 11c).
    bool aligned = !(r.addr & 4);
    if (aligned && r.tag && lookup && r.size == 2) {
      e.rtag = tag_of(g);
      // While a sweep runs over the granule, a capability it may revoke reads
      // either way: the engine may or may not have cleared it yet (REQ_TBRE_19,
      // 24).
      if (active_ && in_sweep(g) && (e.rtag & kTag1) && may_revoke(g))
        e.rtag |= kTag0;
      if (active_ && in_sweep(g) && dont_care_.count(g))
        e.rtag = kTagAny;
    } else if (aligned) {
      e.rtag = kTag0;
    } else {
      // The sticky tag (REQ_TF_09): an unaligned read response presents the tag
      // captured from the last aligned one, whatever the read and its address.
      e.rtag = captured_known_ ? tag_exact(captured_) : kTagAny;
    }
    return e;
  }

  void update_core(const CoreReq &r) {
    bool wr = r.op != kGet, cheriot = r.ena == kMuBi4True,
         tagged = m_.tagged(r.addr);
    bool lookup = cheriot && tagged;
    bool nvm_cap = wr && cheriot && m_.in_nvm(r.addr) && r.tag;
    uint32_t g = tagged ? m_.granule(r.addr) : 0;
    bool tag_set = false;
    CoreExp e = predict_core(r);

    if (nvm_cap) {
      WtrcStep s = wtrc_step(r, g);
      wtrc_open_ = s.open;
      wtrc_g_ = s.g;
      wtrc_w0_ok_ = s.w0_ok;
      tag_set = s.tag_set;
      if (s.alert)
        raise_fatal();
    } else if (wtrc_open_) {
      // Any other request while a capability store to the NVM waits for its W1
      // ([ToO] "Error Handling": out of the W0-W1 sequence).
      raise_fatal();
    }

    if (wr) {
      // The data: forwarded unchanged (REQ_TF_01b); not for a capability store
      // to the NVM, which reaches the host only as reads (REQ_WTRC_01).
      if (!nvm_cap && !r.host_err)
        put_data(r.addr, r.wdata, r.mask);
      if (lookup) {
        // The tag: the store's sideband, so a plain store clears it
        // (REQ_TAG_02, 03); a partial write carries tag 0 (assumption A5). The
        // tag write leaves with the host request in the same cycle (REQ_TF_03,
        // 16a), so the host's answer does not stop it; a meta error aborts it
        // (REQ_RMW_13). A capability store to the NVM sets the tag only when
        // verified (REQ_WTRC_06).
        TagSet nset;
        if (nvm_cap)
          nset = tag_set ? kTag1 : tag_of(g);
        else
          nset = tag_exact(r.tag && r.op == kPutFull);
        // A device error aborts the tag update ([ToO] Error Handling). Keep the
        // old tag, including its comparison witness; neither a refused write
        // nor NVM W0 mutates it.
        if (!r.meta_err && (!nvm_cap || tag_set))
          set_tag(g, nset);
        if (active_ && in_sweep(g))
          watched_.insert(g);  // the core write watch (REQ_TBRE_24)
      }
      // A write leaves the captured tag of a capability load alone
      // (REQ_TF_11b).
      return;
    }

    // An aligned read response captures the tag it presents; an unaligned one
    // clears it. Whether an error response captures or clears is not
    // documented, so the sticky tag is then open.
    bool aligned = !(r.addr & 4);
    if (e.err) {
      captured_known_ = false;
    } else if (!aligned) {
      captured_known_ = true;
      captured_ = false;
    } else {
      captured_known_ = e.rtag != kTagAny;
      captured_ = e.rtag == kTag1;
    }
  }

  // Join a store's before/after tag or a load's possible error/capture, without
  // consulting the DUT's choice. Equal store outcomes stay exact rather than
  // opening an unchanged tag.
  void update_core_possible_fault(const CoreReq &r) {
    TagSet before = tag(r.addr);
    update_core(r);
    if (r.op != kGet && m_.tagged(r.addr)) {
      TagSet after = tag(r.addr);
      if (before != after)
        set_tag(m_.granule(r.addr), before | after);
    } else if (r.op == kGet) {
      captured_known_ = observed_capture_known_ = false;
    }
  }

  // Relational checks on observed tags, separate from the predicted state. An
  // open tag is not a fresh random bit on every read: absent a possible
  // mutation it must stay stable. The sticky tag must also repeat the aligned
  // response's tag on the following unaligned response, even when both values
  // were individually allowed (REQ_TF_09, 11b; [ToO] Tag Filter). Call before
  // update_core. No observation changes tags_, captured_ or a predicted
  // response. A possible sweep mutation invalidates only the memory witness,
  // not the captured response.
  int check_core_tag(const CoreReq &r, bool actual_error, bool actual_tag) {
    int n0 = n_;
    if (r.op != kGet)
      return 0;  // writes leave the captured response alone
    CoreExp e = predict_core(r);
    if (e.err || actual_error || !(e.rtag & tag_exact(actual_tag))) {
      observed_capture_known_ = false;  // error-response capture is unspecified
      return 0;  // the ordinary response comparison reports any independent
                 // mismatch
    }
    bool aligned = !(r.addr & 4);
    if (!aligned) {
      if (observed_capture_known_ && actual_tag != observed_capture_)
        fail("sticky tag differs from the preceding aligned read response");
      observed_capture_ = false;
      observed_capture_known_ = true;
    } else {
      if (r.ena == kMuBi4True && m_.tagged(r.addr) && r.tag && r.size == 2) {
        uint32_t g = m_.granule(r.addr);
        if (active_ && in_sweep(g) && may_revoke(g)) {
          observed_tags_.erase(g);
        } else {
          auto previous = observed_tags_.find(g);
          if (previous != observed_tags_.end() &&
              actual_tag != previous->second)
            fail(
                "stored tag changed between reads without a possible tag "
                "mutation");
          else
            observed_tags_[g] = actual_tag;
        }
      }
      observed_capture_ = actual_tag;
      observed_capture_known_ = true;
    }
    return n_ - n0;
  }

  // A complete transaction checked against the prediction (the cms bench's
  // interface).
  int core(const CoreTxn &t) {
    int n0 = n_;
    CoreReq r{t.op,  t.addr, t.size,     t.mask,    t.wdata,
              t.tag, t.ena,  t.host_err, t.meta_err};
    CoreExp e = predict_core(r);
    char ctx[160];
    std::snprintf(
        ctx, sizeof ctx, "core %s addr=0x%08x size=%u mask=%x tag=%d ena=%x",
        t.op == kGet ? "Get" : (t.op == kPutFull ? "PutFull" : "PutPartial"),
        t.addr, t.size, t.mask, t.tag, t.ena);
    if (t.err != e.err) {
      fail(std::string(ctx) + ": d_error " + std::to_string(t.err) +
           ", expected " + std::to_string(e.err));
    } else if (!t.err) {
      if ((t.rdata & e.rdata_care) != (e.rdata & e.rdata_care)) {
        char s[220];
        std::snprintf(s, sizeof s, "%s: rdata 0x%08x, expected 0x%08x", ctx,
                      t.rdata & e.rdata_care, e.rdata & e.rdata_care);
        fail(s);
      }
      if (!(e.rtag >> t.rtag & 1)) {
        fail(std::string(ctx) + ": tag " + std::to_string(t.rtag) +
             " not allowed (allowed: " + tagset_str(e.rtag) + ")");
      }
    }
    check_core_tag(r, t.err, t.rtag);
    update_core(r);
    return n_ - n0;
  }

  // ---- The bitmap windows: revbm_tl_d (software) and corerevbm_tl (the core's
  // TRVK) ---- [ToO] "Access Checkers": forwarded only in CHERIoT mode, inside
  // the port's region (the bitmap), word-aligned full words, Get or
  // PutFullData; anything else gets an error answer and no alert (REQ_META_03
  // to 07, REQ_ALT_04). Writes from either port follow the rule as written
  // (reading Q45).
  BitmapExp predict_bitmap(uint8_t op, uint32_t off, uint8_t size, uint8_t mask,
                           uint8_t ena) const {
    BitmapExp e{};
    e.err = !bitmap_legal(op, off, size, mask, ena);
    if (!e.err && op == kGet) {
      e.rdata = revbm_[off / 4];
      e.rdata_care = ~revbm_open_[off / 4];
    }
    return e;
  }

  void update_bitmap(uint8_t op, uint32_t off, uint8_t size, uint8_t mask,
                     uint32_t wdata, uint8_t ena) {
    if (!bitmap_legal(op, off, size, mask, ena) || op == kGet)
      return;
    uint32_t w = off / 4;
    if (active_)
      revbm_changed_[w] |=
          revbm_[w] ^ wdata;  // the sweep's lookups may see either value
    revbm_[w] = wdata;
    revbm_open_[w] = 0;
  }

  int bitmap(bool core_port, uint8_t op, uint32_t off, uint8_t size,
             uint8_t mask, uint32_t wdata, uint8_t ena, bool err,
             uint32_t rdata) {
    int n0 = n_;
    BitmapExp e = predict_bitmap(op, off, size, mask, ena);
    char ctx[120];
    std::snprintf(ctx, sizeof ctx, "%s %s off=0x%x ena=%x",
                  core_port ? "corerevbm" : "revbm", op == kGet ? "Get" : "Put",
                  off, ena);
    if (err != e.err) {
      fail(std::string(ctx) + ": d_error " + std::to_string(err) +
           ", expected " + std::to_string(e.err));
    } else if ((rdata & e.rdata_care) != (e.rdata & e.rdata_care)) {
      char s[200];
      std::snprintf(s, sizeof s, "%s: rdata 0x%08x, expected 0x%08x", ctx,
                    rdata, e.rdata);
      fail(s);
    }
    update_bitmap(op, off, size, mask, wdata, ena);
    return n_ - n0;
  }

  // Whether the sweep may clear granule g: a non-sealing capability whose
  // base's bitmap bit is set, or changed during the sweep (the engine may have
  // read either value), or a forced revoke.
  bool may_revoke(uint32_t g) const {
    if (forced_revoke_.count(g))
      return true;
    uint32_t a = m_.granule_addr(g), w0 = get_data(a), w1 = get_data(a + 4);
    if (cap_sealing(w1))
      return false;
    uint32_t base = cap_base(w0, w1);
    if (!m_.in_sram(base))
      return false;
    uint32_t bit = (base - m_.sram_base) >> 3;
    auto ch = revbm_changed_.find(bit / 32);
    return ((revbm_[bit / 32] | revbm_open_[bit / 32]) >> (bit % 32) & 1) ||
           (ch != revbm_changed_.end() && (ch->second >> (bit % 32) & 1));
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
  // The reads the running sweep makes: both words of every capability it covers
  // (theory_of_operation.md "Revocation Engine"); 0 when no sweep runs.
  uint32_t sweep_reads() const { return active_ ? 2 * sweep_caps() : 0; }
  // Whether `addr` is a word the running sweep reads (either word of a
  // capability it covers). The documents fix no order, only that each is read.
  bool sweep_reads_word(uint32_t addr) const {
    return active_ && (addr & 3) == 0 && m_.tagged(addr) &&
           in_sweep(m_.granule(addr));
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
  // The WTRC: a capability store to the NVM ([ToO] "Write-to-Read-and-Compare
  // Filter"). W0 is answered with an error unless it is a full-word PutFullData
  // in sequence that matches the NVM; W1 sets the tag only when it and its W0
  // both matched (REQ_WTRC_04 to 08). A partial word or a broken sequence also
  // raises fatal_fault (REQ_WTRC_10, 11); a mismatch or a failed NVM read does
  // not (REQ_WTRC_09). wtrc_step computes the step and the WTRC's next state;
  // update_core applies it.
  struct WtrcStep {
    bool ok, tag_set, alert;
    bool open, w0_ok;  // the next state
    uint32_t g;
  };
  WtrcStep wtrc_step(const CoreReq &r, uint32_t g) const {
    WtrcStep s{false, false, false, wtrc_open_, wtrc_w0_ok_, wtrc_g_};
    bool full = r.op == kPutFull && r.mask == 0xf && r.size == 2;
    bool match = cms_wtrc_word_match(r.wdata, get_data(r.addr), !full,
                                     r.host_err, r.bad_integrity);
    bool seq_bad;
    if (!(r.addr & 4)) {
      seq_bad = cms_wtrc_sequence_bad(false, wtrc_open_, g, wtrc_g_);
      s.open = true;
      s.g = g;
      s.w0_ok = match && !seq_bad;
      s.ok = s.w0_ok;
    } else {
      seq_bad = cms_wtrc_sequence_bad(true, wtrc_open_, g, wtrc_g_);
      s.ok = cms_wtrc_response_ok(true, wtrc_w0_ok_, match && !seq_bad);
      s.open = false;
      s.tag_set = cms_wtrc_tag_set(true, wtrc_w0_ok_, match && !seq_bad);
    }
    s.alert = !full || seq_bad || r.bad_integrity;
    return s;
  }

  bool bitmap_legal(uint8_t op, uint32_t off, uint8_t size, uint8_t mask,
                    uint8_t ena) const {
    return cms_access_forward(off, 0, m_.revbm_bytes(), op, size, ena) &&
           (op == kGet || mask == 0xf);
  }

  static std::string tagset_str(TagSet s) {
    return s == kTag0 ? "0" : s == kTag1 ? "1" : "0 or 1";
  }

 public:
  void set_mode(uint8_t ena) { mode_ = ena; }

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
