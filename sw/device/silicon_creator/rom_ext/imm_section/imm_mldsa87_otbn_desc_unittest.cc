// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#include "sw/device/silicon_creator/rom_ext/imm_section/imm_mldsa87_otbn_desc.h"

#include <cstddef>
#include <cstdint>
#include <cstring>

#include "gtest/gtest.h"
#include "sw/device/silicon_creator/lib/sigverify/mldsa87_key.h"
#include "sw/device/silicon_creator/rom_ext/imm_section/imm_section_version.h"

#include "hw/top/otbn_regs.h"

namespace imm_mldsa87_otbn_desc_unittest {
namespace {

constexpr size_t kRegionSize = 512;
constexpr size_t kDescOffset = 16;
constexpr size_t kImemOffset = 256;
constexpr size_t kImemSize = 64;
constexpr size_t kDmemOffset = 320;
constexpr size_t kDmemSize = 32;

constexpr size_t kMldsa87KeygenSeedBytes = 32;
constexpr size_t kMldsa87SigZBytes = 4480;
constexpr size_t kMldsa87SigHBytes = sizeof(sigverify_mldsa87_signature_t) -
                                     kMldsa87CTildeBytes - kMldsa87SigZBytes;

static_assert(kDescOffset + sizeof(mldsa87_otbn_desc_t) <= kImemOffset,
              "Descriptor overlaps fake IMEM span");
static_assert(kDmemOffset + kDmemSize <= kRegionSize - kImmVersionSize,
              "Fake DMEM overlaps immutable version footer");

class ImmMldsa87OtbnDescTest : public ::testing::Test {
 protected:
  void SetUp() override {
    std::memset(region_, 0, sizeof(region_));
    imm_start_ = reinterpret_cast<uintptr_t>(region_);
    imm_end_ = imm_start_ + kRegionSize;

    auto *ver = version();
    ver->magic = kImmVersionMagic;
    ver->major = 1;
    ver->minor = 0;
    ver->build_status = ' ';
    ver->commit_hash = 0;
    ver->otbn_desc_offset = kDescOffset;

    mldsa87_otbn_desc_t init = {
        .magic = kMldsa87OtbnDescMagic,
        .version = kMldsa87OtbnDescVersion1,
        .size = sizeof(mldsa87_otbn_desc_t),
        .flags = kMldsa87OtbnFlagKeygenSideload,
        .imm_base_addr = static_cast<uint32_t>(imm_start_),
        .app =
            {
                .imem_start = reinterpret_cast<const uint32_t *>(imm_start_ +
                                                                 kImemOffset),
                .imem_end = reinterpret_cast<const uint32_t *>(
                    imm_start_ + kImemOffset + kImemSize),
                .dmem_data_start = reinterpret_cast<const uint32_t *>(
                    imm_start_ + kDmemOffset),
                .dmem_data_end = reinterpret_cast<const uint32_t *>(
                    imm_start_ + kDmemOffset + kDmemSize),
                .dmem_data_start_addr = 0x100,
            },
        .sym_mode = 0x100,
        .sym_pk_rho = 0x200,
        .sym_sig_c_tilde = 0x1000,
        .sym_mu = 0x2800,
        .sym_verify_res_ok = 0x2900,
        .sym_verify_res_c_tilde_prime = 0x2940,
        .sym_sk_tr = 0x2a80,
        .sym_keygen_xi_share0 = 0x2a00,
        .sym_sig_z = 0x1040,
        .sym_sig_h = 0x21c0,
        .reserved = {0, 0, 0, 0},
    };
    std::memcpy(region_ + kDescOffset, &init, sizeof(init));
  }

  void SetDmemStartAddr(uint32_t addr) {
    std::memcpy(region_ + kDescOffset + offsetof(mldsa87_otbn_desc_t, app) +
                    offsetof(sc_otbn_app_t, dmem_data_start_addr),
                &addr, sizeof(addr));
  }

  imm_section_version_t *version() {
    return reinterpret_cast<imm_section_version_t *>(region_ + kRegionSize -
                                                     kImmVersionSize);
  }

  mldsa87_otbn_desc_t *desc() {
    return reinterpret_cast<mldsa87_otbn_desc_t *>(region_ + kDescOffset);
  }

  void ExpectRejected(uintptr_t start, uintptr_t end, size_t size) {
    const mldsa87_otbn_desc_t *out = desc();
    EXPECT_EQ(imm_mldsa87_otbn_desc_validate(start, end, size, &out),
              kErrorSigverifyBadMldsaOtbnDesc);
    EXPECT_EQ(out, nullptr);
  }

  void ExpectRejected() { ExpectRejected(imm_start_, imm_end_, kRegionSize); }

  alignas(mldsa87_otbn_desc_t) uint8_t region_[kRegionSize]{};
  uintptr_t imm_start_ = 0;
  uintptr_t imm_end_ = 0;
};

TEST_F(ImmMldsa87OtbnDescTest, ValidDescriptorResolves) {
  const mldsa87_otbn_desc_t *out = nullptr;
  EXPECT_EQ(
      imm_mldsa87_otbn_desc_validate(imm_start_, imm_end_, kRegionSize, &out),
      kErrorOk);
  EXPECT_EQ(out, desc());

  // Zero flags (verify-only descriptor without sideload keygen) is valid.
  desc()->flags = 0;
  out = nullptr;
  EXPECT_EQ(
      imm_mldsa87_otbn_desc_validate(imm_start_, imm_end_, kRegionSize, &out),
      kErrorOk);
  EXPECT_EQ(out, desc());

  // Empty initialized DMEM span (`dmem_data_start == dmem_data_end`) is valid.
  desc()->app.dmem_data_end = desc()->app.dmem_data_start;
  out = nullptr;
  EXPECT_EQ(
      imm_mldsa87_otbn_desc_validate(imm_start_, imm_end_, kRegionSize, &out),
      kErrorOk);
  EXPECT_EQ(out, desc());
}

TEST_F(ImmMldsa87OtbnDescTest, RejectsNullOutPointer) {
  EXPECT_EQ(imm_mldsa87_otbn_desc_validate(imm_start_, imm_end_, kRegionSize,
                                           nullptr),
            kErrorSigverifyBadMldsaOtbnDesc);
}

TEST_F(ImmMldsa87OtbnDescTest, Check1BoundsAlignmentAndVersionMagic) {
  // Misaligned `imm_start` or `imm_end`.
  ExpectRejected(imm_start_ + 2, imm_end_, kRegionSize - 2);
  ExpectRejected(imm_start_, imm_end_ - 2, kRegionSize - 2);
  // Inverted or empty bounds.
  ExpectRejected(imm_end_, imm_start_, kRegionSize);
  ExpectRejected(imm_start_, imm_start_, 0);
  // Size mismatch.
  ExpectRejected(imm_start_, imm_end_, kRegionSize - 4);
  // Region too small to contain anything before version footer.
  ExpectRejected(imm_start_, imm_start_ + kImmVersionSize, kImmVersionSize);
  // Bad version footer magic.
  version()->magic ^= 1u;
  ExpectRejected();
}

TEST_F(ImmMldsa87OtbnDescTest, Check2DescriptorOffset) {
  // Absent (0) offset.
  version()->otbn_desc_offset = 0;
  ExpectRejected();

  // Misaligned offset.
  version()->otbn_desc_offset = kDescOffset + 1;
  ExpectRejected();
  version()->otbn_desc_offset = kDescOffset + 2;
  ExpectRejected();

  // Out-of-bounds offset overlapping version footer.
  version()->otbn_desc_offset =
      kRegionSize - kImmVersionSize - sizeof(mldsa87_otbn_desc_t) + 4;
  ExpectRejected();

  // Payload smaller than `sizeof(mldsa87_otbn_desc_t)`.
  const size_t tiny_offset = alignof(mldsa87_otbn_desc_t);
  const size_t tiny_size = kImmVersionSize + tiny_offset;
  auto *tiny_ver = reinterpret_cast<imm_section_version_t *>(
      region_ + tiny_size - kImmVersionSize);
  tiny_ver->magic = kImmVersionMagic;
  tiny_ver->otbn_desc_offset = tiny_offset;
  ExpectRejected(imm_start_, imm_start_ + tiny_size, tiny_size);
}

TEST_F(ImmMldsa87OtbnDescTest, Check3HeaderFields) {
  desc()->magic ^= 1u;
  ExpectRejected();
  SetUp();

  desc()->version = kMldsa87OtbnDescVersion1 + 1;
  ExpectRejected();
  SetUp();

  desc()->size -= 4;
  ExpectRejected();
  SetUp();

  desc()->flags = 1u << 1;
  ExpectRejected();
  SetUp();

  desc()->imm_base_addr ^= 0x1000u;
  ExpectRejected();
  SetUp();

  for (size_t i = 0; i < 4; ++i) {
    SetUp();
    desc()->reserved[i] = 1u;
    ExpectRejected();
  }
}

TEST_F(ImmMldsa87OtbnDescTest, Check4ImemAndDmemSpans) {
  const uintptr_t payload_end = imm_end_ - kImmVersionSize;

  // Empty or inverted IMEM.
  desc()->app.imem_end = desc()->app.imem_start;
  ExpectRejected();
  SetUp();
  desc()->app.imem_end = desc()->app.imem_start - 1;
  ExpectRejected();
  SetUp();

  // Misaligned IMEM start / end.
  desc()->app.imem_start =
      reinterpret_cast<const uint32_t *>(imm_start_ + kImemOffset + 2);
  ExpectRejected();
  SetUp();
  desc()->app.imem_end = reinterpret_cast<const uint32_t *>(
      imm_start_ + kImemOffset + kImemSize - 2);
  ExpectRejected();
  SetUp();

  // IMEM outside `[imm_start, payload_end]`.
  desc()->app.imem_start = reinterpret_cast<const uint32_t *>(imm_start_ - 4);
  ExpectRejected();
  SetUp();
  desc()->app.imem_end = reinterpret_cast<const uint32_t *>(payload_end + 4);
  ExpectRejected();
  SetUp();

  // IMEM exceeding `OTBN_IMEM_SIZE_BYTES`.
  {
    const size_t huge_size = OTBN_IMEM_SIZE_BYTES + 256;
    alignas(mldsa87_otbn_desc_t) static uint8_t
        huge_region[OTBN_IMEM_SIZE_BYTES + 256];
    std::memset(huge_region, 0, sizeof(huge_region));
    const uintptr_t h_start = reinterpret_cast<uintptr_t>(huge_region);
    const uintptr_t h_end = h_start + huge_size;
    auto *h_ver = reinterpret_cast<imm_section_version_t *>(
        huge_region + huge_size - kImmVersionSize);
    *h_ver = *version();
    auto *h_desc =
        reinterpret_cast<mldsa87_otbn_desc_t *>(huge_region + kDescOffset);
    std::memcpy(huge_region + kDescOffset, region_ + kDescOffset,
                sizeof(*h_desc));
    h_desc->imm_base_addr = static_cast<uint32_t>(h_start);
    h_desc->app.imem_start = reinterpret_cast<const uint32_t *>(h_start + 160);
    h_desc->app.imem_end = reinterpret_cast<const uint32_t *>(
        h_start + 160 + OTBN_IMEM_SIZE_BYTES + 4);
    h_desc->app.dmem_data_start = h_desc->app.imem_start;
    h_desc->app.dmem_data_end = h_desc->app.imem_start;
    ExpectRejected(h_start, h_end, huge_size);
  }

  // Inverted DMEM.
  desc()->app.dmem_data_start = desc()->app.dmem_data_end + 1;
  ExpectRejected();
  SetUp();

  // Misaligned DMEM start, end, or target OTBN address.
  desc()->app.dmem_data_start =
      reinterpret_cast<const uint32_t *>(imm_start_ + kDmemOffset + 2);
  ExpectRejected();
  SetUp();
  desc()->app.dmem_data_end = reinterpret_cast<const uint32_t *>(
      imm_start_ + kDmemOffset + kDmemSize - 2);
  ExpectRejected();
  SetUp();
  SetDmemStartAddr(0x102);
  ExpectRejected();
  SetUp();

  // DMEM outside `[imm_start, payload_end]`.
  desc()->app.dmem_data_start =
      reinterpret_cast<const uint32_t *>(imm_start_ - 4);
  ExpectRejected();
  SetUp();
  desc()->app.dmem_data_end =
      reinterpret_cast<const uint32_t *>(payload_end + 4);
  ExpectRejected();
  SetUp();

  // DMEM load address + length overflows `OTBN_DMEM_SIZE_BYTES`.
  SetDmemStartAddr(OTBN_DMEM_SIZE_BYTES - kDmemSize + 4);
  ExpectRejected();
}

TEST_F(ImmMldsa87OtbnDescTest, Check5DmemSymbolsAlignmentAndBounds) {
  struct SymCase {
    sc_otbn_addr_t mldsa87_otbn_desc_t::*field;
    size_t len;
  };
  const SymCase kCases[] = {
      {&mldsa87_otbn_desc_t::sym_mode, sizeof(uint32_t)},
      {&mldsa87_otbn_desc_t::sym_pk_rho, kSigverifyMldsa87PkBytes},
      {&mldsa87_otbn_desc_t::sym_sig_c_tilde,
       sizeof(sigverify_mldsa87_signature_t)},
      {&mldsa87_otbn_desc_t::sym_mu, kMldsa87MuWords * sizeof(uint32_t)},
      {&mldsa87_otbn_desc_t::sym_verify_res_ok, sizeof(uint32_t)},
      {&mldsa87_otbn_desc_t::sym_verify_res_c_tilde_prime, kMldsa87CTildeBytes},
      {&mldsa87_otbn_desc_t::sym_sk_tr, kMldsa87TrWords * sizeof(uint32_t)},
      {&mldsa87_otbn_desc_t::sym_keygen_xi_share0, kMldsa87KeygenSeedBytes},
      {&mldsa87_otbn_desc_t::sym_sig_z, kMldsa87SigZBytes},
      {&mldsa87_otbn_desc_t::sym_sig_h, kMldsa87SigHBytes},
  };

  for (const auto &tc : kCases) {
    // Exact upper boundary fits (keep contiguous signature symbols together).
    SetUp();
    if (tc.field == &mldsa87_otbn_desc_t::sym_sig_c_tilde ||
        tc.field == &mldsa87_otbn_desc_t::sym_sig_z ||
        tc.field == &mldsa87_otbn_desc_t::sym_sig_h) {
      const sc_otbn_addr_t base = static_cast<sc_otbn_addr_t>(
          OTBN_DMEM_SIZE_BYTES - sizeof(sigverify_mldsa87_signature_t));
      desc()->sym_sig_c_tilde = base;
      desc()->sym_sig_z = base + kMldsa87CTildeBytes;
      desc()->sym_sig_h = desc()->sym_sig_z + kMldsa87SigZBytes;
    } else {
      desc()->*(tc.field) =
          static_cast<sc_otbn_addr_t>(OTBN_DMEM_SIZE_BYTES - tc.len);
    }
    const mldsa87_otbn_desc_t *out = nullptr;
    EXPECT_EQ(
        imm_mldsa87_otbn_desc_validate(imm_start_, imm_end_, kRegionSize, &out),
        kErrorOk);

    // Misaligned symbol is rejected.
    SetUp();
    desc()->*(tc.field) |= 2u;
    ExpectRejected();

    // One word past `OTBN_DMEM_SIZE_BYTES - len` is rejected.
    SetUp();
    desc()->*(tc.field) =
        static_cast<sc_otbn_addr_t>(OTBN_DMEM_SIZE_BYTES - tc.len + 4);
    ExpectRejected();
  }
}

}  // namespace
}  // namespace imm_mldsa87_otbn_desc_unittest
