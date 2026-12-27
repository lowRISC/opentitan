# Copyright lowRISC contributors (OpenTitan project).
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0
#
# Defines paths to signals that require non-zero isolation values in UPF.

# The LC OFF value is set to 0x1010 in RTL. Note that changing this encoding has
# implications on isolation cell values in RTL. Do not change this unless
# absolutely needed. See #4244 for the audit / discussion about which ports
# should have nonzero values.
set UPF_ISO_LC_OFF_PORTS_CLAMP1 {
  top_earlgrey/earlgrey_pd_aon/u_aon_timer/lc_escalate_en_i[3] \
  top_earlgrey/earlgrey_pd_aon/u_aon_timer/lc_escalate_en_i[1] \
  top_earlgrey/earlgrey_pd_aon/u_pinmux_part_primary/lc_escalate_en_i[3]   \
  top_earlgrey/earlgrey_pd_aon/u_pinmux_part_primary/lc_escalate_en_i[1]   \
  top_earlgrey/earlgrey_pd_aon/u_pinmux_part_primary/lc_check_byp_en_i[3]  \
  top_earlgrey/earlgrey_pd_aon/u_pinmux_part_primary/lc_check_byp_en_i[1]
}

# The I3C Target Reset Detector can only wake the chip from deep sleep while these inputs are 1.
# See "Target Reset Detector" in hw/ip/i3c/doc/integration_notes.md. Its other request bits are
# isolated to 0.
set UPF_ISO_I3C_WAKE_PORTS_CLAMP1 {
  top_earlgrey/earlgrey_pd_aon/u_i3c0_part_secondary/rstdet_enable_i   \
  top_earlgrey/earlgrey_pd_aon/u_i3c0_part_secondary/rstdet_i[3]       \
  top_earlgrey/earlgrey_pd_aon/u_i3c0_part_secondary/rstdet_i[2]
}
