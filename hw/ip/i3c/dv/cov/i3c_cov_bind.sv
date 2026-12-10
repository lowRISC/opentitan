// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

// Binds the I3C functional coverage interface into the top level of the I3C block.
module i3c_cov_bind;

  bind i3c_part_primary i3c_cov_if #(
    .NumTargets    (NumTargets),
    .ClkFreq       (ClkFreq),
    .PrimaryCtrl   (PrimaryCtrl),
    .Target        (Target),
    .SWDirectMsgBuf(SWDirectMsgBuf),
    .SWDirEnIFetch (SWDirEnIFetch),
    .HalfCycleScl  (HalfCycleScl),
    .TargetExt     (TargetExt)
  ) u_i3c_cov_if (
    .clk_i,
    .rst_ni
  );

endmodule
