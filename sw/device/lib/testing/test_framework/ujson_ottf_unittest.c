// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

// The response macros do not compile as C++, so this test is plain C.

#include "sw/device/lib/testing/test_framework/ujson_ottf.h"

#include <stdbool.h>
#include <stdio.h>
#include <string.h>

#include "sw/device/lib/base/status.h"
#include "sw/device/lib/ujson/ujson.h"

#define MODULE_ID MAKE_MODULE_ID('u', 'o', 't')

typedef struct console {
  char out[128];
  size_t len;
  size_t flushes;
} console_t;

static status_t console_putbuf(void *ctx, const char *buf, size_t len) {
  console_t *console = ctx;
  if (len >= sizeof(console->out) - console->len) {
    return RESOURCE_EXHAUSTED();
  }
  memcpy(&console->out[console->len], buf, len);
  console->len += len;
  return OK_STATUS((int32_t)len);
}

static status_t console_flushbuf(void *ctx) {
  ((console_t *)ctx)->flushes++;
  return OK_STATUS();
}

static status_t send_error(ujson_t *ctx) {
  RESP_ERR(ctx, INVALID_ARGUMENT(7));
  return OK_STATUS();
}

static status_t send_ok_no_crc(ujson_t *ctx) {
  status_t status = OK_STATUS();
  return RESP_OK_NO_CRC(ujson_serialize_status_t, ctx, &status);
}

static bool check(status_t (*send)(ujson_t *), const char *expected) {
  console_t console = {0};
  ujson_t uj = ujson_init(&console, NULL, console_putbuf, console_flushbuf);
  if (status_ok(send(&uj)) && strcmp(console.out, expected) == 0 &&
      console.flushes == 1) {
    return true;
  }
  printf("Expected: %sSent (%zu flushes): %s\n", expected, console.flushes,
         console.out);
  return false;
}

int main(void) {
  // The CRC covers only the JSON text.
  bool ok =
      check(send_error,
            "RESP_ERR:{\"InvalidArgument\":[\"UOT\",7]} CRC:3418221932\n");
  ok &= check(send_ok_no_crc, "RESP_OK:{\"Ok\":0} CRC:0\n");
  return ok ? 0 : 1;
}
