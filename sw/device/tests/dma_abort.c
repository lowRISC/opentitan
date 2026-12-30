// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#include "hw/top/dt/dma.h"
#include "hw/top/dt/pinmux.h"
#include "hw/top/dt/spi_host.h"
#include "sw/device/lib/arch/device.h"
#include "sw/device/lib/base/macros.h"
#include "sw/device/lib/base/mmio.h"
#include "sw/device/lib/dif/dif_base.h"
#include "sw/device/lib/dif/dif_dma.h"
#include "sw/device/lib/dif/dif_spi_host.h"
#include "sw/device/lib/runtime/hart.h"
#include "sw/device/lib/runtime/log.h"
#include "sw/device/lib/testing/dma_testutils.h"
#include "sw/device/lib/testing/pinmux_testutils.h"
#include "sw/device/lib/testing/rand_testutils.h"
#include "sw/device/lib/testing/test_framework/check.h"
#include "sw/device/lib/testing/test_framework/ottf_main.h"
#include "sw/device/lib/testing/test_framework/status.h"

// The TX_SIZE must be in sync with the data size in spi_device_dma_seq.sv
// 1 SPI segment can only transfer at maximum 512 bytes
#define TX_SIZE 512
#define CHUNK_SIZE 32 * 4  // Half the SPI host FIFO size

OTTF_DEFINE_TEST_CONFIG();

enum {
  kSoftwareBarrierTimeoutUsec = 500,
};

// This location will be update from SV
static volatile const uint8_t kSoftwareBarrier = 0;

// Expected digest value gets backdoor'ed from the hardware. These must be const
// to be placed in the CTN RAM: the testbench cannot backdoor-write the main RAM
// correctly (#23926).
static volatile const uint32_t kShaDigestExpData[16];
static volatile const uint8_t kShaMode;

uint32_t digest[16];
uint8_t received_data[TX_SIZE] __attribute__((aligned(4)));

static dif_spi_host_t spi_host;
static dif_pinmux_t pinmux;
static dif_dma_t dma;

bool test_main(void) {
  // Initialize the pinmux.
  CHECK_DIF_OK(dif_pinmux_init_from_dt(kDtPinmux, &pinmux));
  pinmux_testutils_init(&pinmux);

  // Initialise DMA.
  CHECK_DIF_OK(dif_dma_init_from_dt(kDtDma, &dma));

  // Setup pinmux if required, enable weak pull-up on relevant pads
  setup_pads_spi_host0(&pinmux);  // direct

  // Setup spi host configuration
  CHECK_DIF_OK(dif_spi_host_init_from_dt((dt_spi_host_t)0, &spi_host));
  init_spi_host(&spi_host, (uint32_t)kClockFreqHiSpeedPeripheralHz,
                CHUNK_SIZE / 4);

  // DV sync message
  LOG_INFO("spi host configuration complete");

  setup_spi_dma_transaction(&spi_host, &dma, &received_data[0], CHUNK_SIZE,
                            TX_SIZE);

  CHECK_DIF_OK(dif_dma_start(&dma, kShaMode));

  // Wait until the DMA has started to abort the transfer
  IBEX_SPIN_FOR(kSoftwareBarrier == 1, kSoftwareBarrierTimeoutUsec);

  CHECK_DIF_OK(dif_dma_abort(&dma));

  dif_dma_status_t status;
  CHECK_DIF_OK(dif_dma_status_get(&dma, &status));

  CHECK(status & kDifDmaStatusAborted, "Abort bit not set");
  CHECK(!(status & kDifDmaStatusDone), "Transfer finished before the abort");

  // Reset and re-init the SPI
  init_spi_host(&spi_host, (uint32_t)kClockFreqHiSpeedPeripheralHz,
                CHUNK_SIZE / 4);
  LOG_INFO("spi host re-configuration complete");

  // Do the second transaction
  setup_spi_dma_transaction(&spi_host, &dma, &received_data[0], CHUNK_SIZE,
                            TX_SIZE);
  CHECK_DIF_OK(dif_dma_start(&dma, kShaMode));
  CHECK_DIF_OK(dif_dma_status_poll(&dma, kDifDmaStatusDone));

  CHECK_DIF_OK(dif_dma_sha2_digest_get(&dma, kShaMode, digest));

  // The digest length is in 32-bit words. Read the expected digest with
  // volatile accesses so that the compiler keeps the backdoor-written object.
  uint32_t digest_len;
  CHECK_DIF_OK(dif_dma_get_digest_length(kShaMode, &digest_len));
  uint32_t exp_digest[ARRAYSIZE(kShaDigestExpData)];
  for (size_t i = 0; i < ARRAYSIZE(exp_digest); ++i) {
    exp_digest[i] = kShaDigestExpData[i];
  }
  CHECK_ARRAYS_EQ(digest, exp_digest, digest_len);

  return true;
}
