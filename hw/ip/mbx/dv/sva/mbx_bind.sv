// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

module mbx_bind;

  // Bind the mbx_assert module into each instance of mbx. This is passed the parameters from mbx,
  // together with all of its ports.
  bind mbx mbx_assert #(.AlertAsyncOn(AlertAsyncOn),
                        .AlertSkewCycles(AlertSkewCycles),
                        .CfgSramAddrWidth(CfgSramAddrWidth),
                        .CfgSramDataWidth(CfgSramDataWidth),
                        .CfgObjectSizeWidth(CfgObjectSizeWidth),
                        .DoeIrqSupport(DoeIrqSupport),
                        .DoeAsyncMsgSupport(DoeAsyncMsgSupport),
                        .EnableRacl(EnableRacl),
                        .RaclErrorRsp(RaclErrorRsp),
                        .RaclPolicySelVecSoc(RaclPolicySelVecSoc),
                        .RaclPolicySelWinSocWdata(RaclPolicySelWinSocWdata),
                        .RaclPolicySelWinSocRdata(RaclPolicySelWinSocRdata),
                        .RaclPolicySelVecCore(RaclPolicySelVecCore))
    u_mbx_assert (.*);

endmodule : mbx_bind
