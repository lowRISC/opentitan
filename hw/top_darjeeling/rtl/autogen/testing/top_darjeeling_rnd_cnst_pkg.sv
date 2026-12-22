// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0
//
// ------------------- W A R N I N G: A U T O - G E N E R A T E D   C O D E !! -------------------//
// PLEASE DO NOT HAND-EDIT THIS FILE. IT HAS BEEN AUTO-GENERATED WITH THE FOLLOWING COMMAND:
//
// util/topgen.py -t hw/top_darjeeling/data/top_darjeeling.hjson
//                -o hw/top_darjeeling/
//
// File is generated based on the following seed configuration:
//   hw/top_darjeeling/data/top_darjeeling_seed.testing.hjson


package top_darjeeling_rnd_cnst_pkg;

  ////////////////////////////////////////////
  // otp_ctrl
  ////////////////////////////////////////////
  // Compile-time random bits for initial LFSR seed
  parameter otp_ctrl_top_specific_pkg::lfsr_seed_t RndCnstOtpCtrlLfsrSeed = {
    40'h0E_351EB334
  };

  // Compile-time random permutation for LFSR output
  parameter otp_ctrl_top_specific_pkg::lfsr_perm_t RndCnstOtpCtrlLfsrPerm = {
    240'h9D76_DF35C4A2_0E475855_A2C94414_C6080204_51E1CF16_64213253_968198CA
  };

  // Compile-time random permutation for scrambling key/nonce register reset value
  parameter otp_ctrl_top_specific_pkg::scrmbl_key_init_t RndCnstOtpCtrlScrmblKeyInit = {
    256'h8A9D940B_11284051_926EAB33_74D59F34_2CC5A50B_94886C60_C8133D74_1E81E9E3
  };

  // Compile-time scrambling key
  parameter otp_ctrl_top_specific_pkg::key_t RndCnstOtpCtrlScrmblKey0 = {
    128'h688A9A20_B68E0D35_660E593F_560F6866
  };

  // Compile-time scrambling key
  parameter otp_ctrl_top_specific_pkg::key_t RndCnstOtpCtrlScrmblKey1 = {
    128'hA1AD90A5_09423977_40AB78C5_737A2379
  };

  // Compile-time scrambling key
  parameter otp_ctrl_top_specific_pkg::key_t RndCnstOtpCtrlScrmblKey2 = {
    128'hC2EDE5B2_5EC5514B_680CCAAB_361C3F85
  };

  // Compile-time scrambling key
  parameter otp_ctrl_top_specific_pkg::key_t RndCnstOtpCtrlScrmblKey3 = {
    128'h8E1C5CCC_C121A2C9_5D21294D_190AB75C
  };

  // Compile-time digest const
  parameter otp_ctrl_top_specific_pkg::digest_const_t RndCnstOtpCtrlDigestConst0 = {
    128'h09C87E42_745452D8_A010A9F0_EF3221D5
  };

  // Compile-time digest const
  parameter otp_ctrl_top_specific_pkg::digest_const_t RndCnstOtpCtrlDigestConst1 = {
    128'h4DCBA329_FF2F7D4B_8A3ACDB3_25087FAB
  };

  // Compile-time digest initial vector
  parameter otp_ctrl_top_specific_pkg::digest_iv_t RndCnstOtpCtrlDigestIV0 = {
    64'hA0806E02_A1FBA55B
  };

  // Compile-time digest initial vector
  parameter otp_ctrl_top_specific_pkg::digest_iv_t RndCnstOtpCtrlDigestIV1 = {
    64'h9BD623E4_0AEC9B61
  };

  // OTP invalid partition default for buffered partitions
  parameter logic [131071:0] RndCnstOtpCtrlPartInvDefault = {
    704'({
      320'h7F376E7B2B2FF8C045515694E825B339521702FCBCF4F542A24E15352C559FDC167C84BFDB86457,
      384'h3F145A8BF5BE7640D7AAF2481067180FD08F694A5F790581D728BD369D03F8087A60A7F8ED956442C9CFF0F99E594C73
    }),
    384'({
      64'h0,
      64'hD25CF1FDBA64AF04,
      256'h6149B9FF4F5979607AEAD63A44F896431DF745A52C5AF5FDF86D2CE9FA1041C4
    }),
    1280'({
      64'h0,
      64'hF29E32E9E581EE74,
      256'h9C47222C695C123916E90F1BDDE834C31D3EEF689E998822EDDEB20732F666FA,
      384'hC1FBFF3B68368C5AFEDCDEE44F5D8D84276D9C42B4B5C6539C73A2705A4682BAA1885457797963C3980BFF063FC8BC64,
      384'h4C8FD64171EDB20835AEF32CF20B0C620E9AF6C53593DAEC8E3CAA2E495A897602E2904AA8A7090712CF9A372BE9C2B9,
      128'hEFF32B59C0A86294D9767FDCB4745699
    }),
    256'({
      64'h0,
      64'h18E89A42A1CBF7CC,
      128'h2552A6AA7830346413591B15ED255318
    }),
    384'({
      64'h0,
      64'h506068E7D20C8309,
      128'hB5742826D2CE8D8BB874DDD1DBCA5322,
      128'h1FB5110B0618183CBF722F142EF9FACF
    }),
    128'({
      64'hBA37DEB973D827E0,
      24'h0, // unallocated space
      8'h69,
      32'h0
    }),
    576'({
      64'h5A7F3E2373A78AA2,
      256'hE78E601C1704C34A6DFD043E96E1EF76D15C0798EF406091D605165216FD3F85,
      256'h58B183F3D37975B4A9524DE21084A9D64BBA835C10B5E29043022273F7AFBF68
    }),
    78720'({
      64'h8688686A7D26F94A,
      5120'h0, // unallocated space
      73536'h0
    }),
    8192'({
      8192'h0
    }),
    2624'({
      64'hDDF650F1A00008EE,
      1280'h0,
      1280'h0
    }),
    2624'({
      64'h1F2A6BD606D55F72,
      1280'h0,
      1280'h0
    }),
    2624'({
      64'h6FB88C3B4FD535BD,
      1280'h0,
      1280'h0
    }),
    2624'({
      64'hCA832DA13EB53FEA,
      1280'h0,
      1280'h0
    }),
    2624'({
      64'h28B1AE331BF3824C,
      1280'h0,
      1280'h0
    }),
    2624'({
      64'hEBAA1ACD79D438BB,
      1280'h0,
      1280'h0
    }),
    2624'({
      64'h8A4FE08CE276C9C9,
      1280'h0,
      1280'h0
    }),
    2624'({
      64'hB5A6FD9823EB9F1C,
      1280'h0,
      1280'h0
    }),
    11392'({
      64'hB51350C5C23EBE77,
      32'h0, // unallocated space
      6144'h0,
      1280'h0,
      1280'h0,
      1280'h0,
      32'h0,
      1280'h0
    }),
    384'({
      128'h0,
      128'h0,
      128'h0
    }),
    4800'({
      64'hFDEEF22E74536D01,
      32'h0,
      32'h0,
      32'h0,
      32'h0,
      32'h0,
      32'h0,
      32'h0,
      32'h0,
      512'h0,
      128'h0,
      128'h0,
      224'h0,
      3360'h0,
      32'h0,
      32'h0,
      32'h0,
      32'h0
    }),
    2368'({
      64'h4BEDD6920E68A84C,
      32'h0,
      32'h0,
      32'h0,
      32'h0,
      32'h0,
      32'h0,
      32'h0,
      32'h0,
      32'h0,
      32'h0,
      32'h0,
      32'h0,
      32'h0,
      32'h0,
      32'h0,
      32'h0,
      32'h0,
      32'h0,
      32'h0,
      32'h0,
      32'h0,
      32'h0,
      32'h0,
      32'h0,
      32'h0,
      64'h0,
      32'h0,
      64'h0,
      32'h0,
      32'h0,
      256'h0,
      32'h0,
      992'h0
    }),
    512'({
      64'hF9D303313B0977A8,
      448'h0
    })
  };

  ////////////////////////////////////////////
  // lc_ctrl
  ////////////////////////////////////////////
  // Diversification value used for all invalid life cycle states.
  parameter lc_ctrl_pkg::lc_keymgr_div_t RndCnstLcCtrlLcKeymgrDivInvalid = {
    128'h41EA5310_B8F1A197_11F77E33_79292B9D
  };

  // Diversification value used for the TEST_UNLOCKED* life cycle states.
  parameter lc_ctrl_pkg::lc_keymgr_div_t RndCnstLcCtrlLcKeymgrDivTestUnlocked = {
    128'h7C25830B_C60CFC3A_30C60066_38C9B55D
  };

  // Diversification value used for the DEV life cycle state.
  parameter lc_ctrl_pkg::lc_keymgr_div_t RndCnstLcCtrlLcKeymgrDivDev = {
    128'h94252363_630580BB_66965E86_19A43D50
  };

  // Diversification value used for the PROD/PROD_END life cycle states.
  parameter lc_ctrl_pkg::lc_keymgr_div_t RndCnstLcCtrlLcKeymgrDivProduction = {
    128'hFB5CCE74_939ABEFF_D6B32303_6C9A9B53
  };

  // Diversification value used for the RMA life cycle state.
  parameter lc_ctrl_pkg::lc_keymgr_div_t RndCnstLcCtrlLcKeymgrDivRma = {
    128'h311690EF_F56ADBBC_A5795960_0A254F09
  };

  // Compile-time random bits used for invalid tokens in the token mux
  parameter lc_ctrl_pkg::lc_token_mux_t RndCnstLcCtrlInvalidTokens = {
    256'h43102EA7_EF6A5D5C_A3C2E005_383D5E09_0DF28306_2AEA54FB_76F849EF_6C188631,
    256'hE25CE48C_F05AD75C_48145A75_77B86B3D_266AB553_5F60D245_6F33983E_E2A6E984,
    256'hCF67A5FC_FA4D91CC_C4B270A9_C0DFD4AB_D37BCDE2_CFC891E9_19BD3FED_814528A6,
    256'h93BFA529_2F2DFCCE_DB7CCDFD_D578F233_3A1F0504_F68D524A_A3E3591D_67A16D74
  };

  ////////////////////////////////////////////
  // alert_handler
  ////////////////////////////////////////////
  // Compile-time random bits for initial LFSR seed
  parameter alert_handler_pkg::lfsr_seed_t RndCnstAlertHandlerLfsrSeed = {
    32'hDAF3B57C
  };

  // Compile-time random permutation for LFSR output
  parameter alert_handler_pkg::lfsr_perm_t RndCnstAlertHandlerLfsrPerm = {
    160'h765AADCB_E3432011_44173609_A3F6BE2D_9E95F293
  };

  ////////////////////////////////////////////
  // sram_ctrl_ret
  ////////////////////////////////////////////
  // Compile-time random reset value for SRAM scrambling key.
  parameter otp_ctrl_pkg::sram_key_t RndCnstSramCtrlRetSramKey = {
    128'h83649C34_BA28A095_834D6B17_9CE1EA0F
  };

  // Compile-time random reset value for SRAM scrambling nonce.
  parameter otp_ctrl_pkg::sram_nonce_t RndCnstSramCtrlRetSramNonce = {
    128'h03668575_5DFFF425_277D7085_FB496883
  };

  // Compile-time random bits for initial LFSR seed
  parameter sram_ctrl_pkg::lfsr_seed_t RndCnstSramCtrlRetLfsrSeed = {
    64'hC0A1A43A_09DE84D0
  };

  // Compile-time random permutation for LFSR output
  parameter sram_ctrl_pkg::lfsr_perm_t RndCnstSramCtrlRetLfsrPerm = {
    128'h4BA2D01D_7D72B424_F199961B_71D7E990,
    256'hE6AED08F_3D28C7A7_C01E14F8_6E605950_CFB3F86B_3738B6EC_5BE3DE52_6A028444
  };

  ////////////////////////////////////////////
  // aes
  ////////////////////////////////////////////
  // Default seed of the PRNG used for register clearing.
  parameter aes_pkg::clearing_lfsr_seed_t RndCnstAesClearingLfsrSeed = {
    64'h6C9C3EB6_42EB1ACA
  };

  // Permutation applied to the LFSR of the PRNG used for clearing.
  parameter aes_pkg::clearing_lfsr_perm_t RndCnstAesClearingLfsrPerm = {
    128'hDCE97443_650686DB_00CD6363_63521C09,
    256'h9CABF113_FE2EA541_6F976432_88120FA8_BDFF0B87_4DF9F110_9A4A9BB5_DA1787AF
  };

  // Permutation applied to the clearing PRNG output for clearing the second share of registers.
  parameter aes_pkg::clearing_lfsr_perm_t RndCnstAesClearingSharePerm = {
    128'h2F307E36_F6EC8D64_D90341A6_DB128EC1,
    256'hA810FC25_52B7CBB5_DF2F7A70_C22589DE_4F504258_0C7AC5A5_1E1F8579_E4EE87AA
  };

  // Default seed of the PRNG used for masking.
  parameter aes_pkg::masking_lfsr_seed_t RndCnstAesMaskingLfsrSeed = {
    32'hD359AF4E,
    256'h1772D2DF_5EA72159_903733DD_9E07D539_B3D1CC34_E222D348_EA358B2D_341AC491
  };

  // Permutation applied to the output of the PRNG used for masking.
  parameter aes_pkg::masking_lfsr_perm_t RndCnstAesMaskingLfsrPerm = {
    256'h6A9D0845_6F558290_782B9632_720F4239_9E3E9A09_75251871_9B4E0310_54336743,
    256'h957C1720_7921974C_70982E19_0E276004_847A668A_6234743A_5B3F5922_5F835752,
    256'h154D4689_86026891_731D0B44_5E530D01_6580112A_5C4B932C_767F3037_1E7D077E,
    256'h168B0523_857B2600_8F6E4724_1F286C31_1A5A2D41_35291287_4F88946B_9C564A81,
    256'h36996940_8E1B519F_58132F63_8D3B618C_140A7706_6D385D49_0C3C6450_921C483D
  };

  ////////////////////////////////////////////
  // kmac
  ////////////////////////////////////////////
  // Compile-time random data for PRNG default seed
  parameter kmac_pkg::lfsr_seed_t RndCnstKmacLfsrSeed = {
    32'hC3482AB3,
    256'hBDCBD9FE_825728F7_BA40A22C_9719C5D7_C160F492_D0E87576_31EBF752_A1E5604E
  };

  // Compile-time random permutation for PRNG output
  parameter kmac_pkg::lfsr_perm_t RndCnstKmacLfsrPerm = {
    64'hA21EBB4E_DCBA525B,
    256'h448014C8_D9F58E4E_C724C9A1_B68E321C_354D42E8_80D31A20_37FA3BBE_6EF40520,
    256'h3B9D54E6_1A228050_2F058C50_F97DCFC1_E657FC89_797119FC_771820F8_793190D7,
    256'h3A511499_01F6C149_B8029312_2B108A5B_8679588D_28DD6812_59625699_B65C0591,
    256'h4F7C9861_B2120FF1_579D181F_D6EADDE2_A9C4B0C1_8F29DD6B_F15F9BCC_76F69AC2,
    256'h6FABBAB1_C5D30518_DAC119F2_C611B50F_60585C15_AB3498E9_A8995AD8_46006C2A,
    256'hB8EF1125_22A5C562_0BB2B70F_528F7274_066F8A68_55F7C614_8C0AE30B_D78424FF,
    256'h4EAB52F9_EC16A470_81892C04_FB24923C_C764A625_800083B6_6D5942A0_105BA247,
    256'hD5714E65_0E1981D1_9ED926B4_8436CE6A_81BB85C4_01C58A71_03CC2253_C362C875,
    256'h5550C250_6EB0B5B1_E268F427_E8D4F50D_A2AC395C_09BFC732_19B6122F_0A55D27D,
    256'h65E5E9AA_8A4B9208_786D447C_4105B9E8_768A6A54_ADD5C528_A064039C_542B8216,
    256'h5C438EAC_F5E71C86_17201E24_7CD22B92_BB840EA7_B5E12156_DA61449A_E6378CD5,
    256'h391A6665_1930C96B_79D8C042_D3CA7645_590162C4_1AE7C961_33486066_FDAEB88F,
    256'h90CA9F9D_091540C6_5D1FC52C_0E720F04_7410956A_174C2B7E_84ABCDD4_3097C4A9,
    256'hC193C18A_487AC00C_A5459349_C0D6922D_A5EC682A_4B4483B6_E9CE8CCF_D69427BF,
    256'h45716490_C52C5926_7AB29CA2_3D40569E_4B1E1B60_0B389C98_22E8E049_D993064B,
    256'hDD0B608F_8008FC73_2AB03070_62D8D4D2_ED54CAA5_1D594AE1_619EC1AB_E2E66AD2,
    256'hA7ADB1D2_69816EBA_759B5A98_53AC2C7B_DF055EF4_4FABA865_D059C268_D1105A45,
    256'h295AB80C_C3DAF651_899B833D_040F8A02_6DAB4294_1AFA4D59_9B3660D1_8316346C,
    256'h5DC30197_09DC81CC_DA907B17_F1976E32_3041C808_B84B1BC8_256B56CD_E6A5CDBC,
    256'h5023723D_5DDDD290_6E8F2305_C19E84E3_94FCD792_87963208_B423F04E_A80E6F5A,
    256'h32509199_D1BE856B_C6141B12_C7DD7C6E_CB7A0C0C_58311142_87E0C538_90C9659C,
    256'hBA1FD988_83A44D82_04A18369_C72EAC8E_08841C36_13ACE871_4D1957D4_7AFEBED7,
    256'hB351B760_CD66D0C8_B01766A1_E05086A5_FC23A5A7_0472F807_52D05EF2_9CF0B374,
    256'h417D0B6B_A9565B27_7B7C3A6C_66EBB1DE_40E84325_A037C554_59547DAF_64DC942F,
    256'h2D57EE6C_B5E14131_088F8F55_608C3C5C_968E867C_4158A29B_B23138D9_005F824A,
    256'hCA234D8A_C96E90A2_D0E00D60_A0A41AF2_B4078B24_5C624454_CA4E1FA0_E4261E04,
    256'h272CC028_A870EAD9_2222B983_806A4514_3066E5C6_1D6BF804_5E1A46DC_0C00974E,
    256'h0A3DEA69_CBFA9AB9_9A00F394_D0AA96F7_9A4E28C4_D612358B_D1A5D5DA_7B837330,
    256'h9782D5D3_B30A47D2_F9D52E05_11391266_A9678646_72B96612_AC110D0C_EAA6A3C7,
    256'h71A2BCA2_32C8E18E_71514E84_E07E2645_16B13CC3_A2A6C9F9_B365CB62_0E089DF4,
    256'h8CB49F8D_919A2196_8BA9507C_2F58199C_FE24CFBA_00FA2795_E585E92D_D2471CB5
  };

  // Compile-time random data for PRNG buffer default seed
  parameter kmac_pkg::buffer_lfsr_seed_t RndCnstKmacBufferLfsrSeed = {
    32'hAAA10AB2,
    256'h1A2E555F_9C275448_19D33EE8_4643AE40_41DF18E9_DC7308C4_DFFBADB2_1EE34942,
    256'h0A86AA89_6F9C71C5_5E715850_50F176EE_4E48EFD9_CFE992E6_A6AC047A_CA69C279,
    256'h96723A3C_102D7CFC_28A87FC5_1CAC4BBB_9C954593_497AFF69_31EC1FCD_1B3A08AA
  };

  // Compile-time random permutation for LFSR Message output
  parameter kmac_pkg::msg_perm_t RndCnstKmacMsgPerm = {
    128'h30A5C18B_7F63450F_16A65184_6782EC4C,
    256'h50959A47_686AED5B_87A25CC4_07BB9E01_F9FB63C8_AB0AED50_DFF23B3B_D20D87F4
  };

  ////////////////////////////////////////////
  // otbn
  ////////////////////////////////////////////
  // Default seed of the PRNG used for URND.
  parameter otbn_pkg::urnd_prng_seed_t RndCnstOtbnUrndPrngSeed = {
    32'h585CE395,
    256'h31C9B878_07E0D73D_511ED060_BD3606F0_A80CB0BB_5C547BD5_3E03BEBE_0B57CA37
  };

  // Compile-time random permutation applied to the primary URND output, directly after the PRNG and before it is distributed to the rest of the design.
  parameter otbn_pkg::urnd_perm_t RndCnstOtbnUrndPerm = {
    173'h1151_71E67E50_ADA780C6_5384693A_416E4B1E_26B9CB82,
    256'h22318B0A_67668850_9652669D_46700913_BDDB048A_8C09D38B_3934D5BC_677E131F,
    256'hC1051578_1AAA60AC_A267854A_FA623EB3_C9D12622_C07924D3_1C1A86CC_D618E548,
    256'hA6622203_90D90BAA_A245B190_142539B3_86831D0B_0745B3E8_F85424A3_4013EF50,
    256'h695D1E50_609235E8_6EEA643A_EED9132A_E1171863_5AD04B6A_5688F337_A4A97486,
    256'hAE8615C3_236A1CAF_7E5BD60F_76C2F08A_8AF7B0A3_816A55D8_FC48B6B2_17DC57F6,
    256'h8A1414E7_C1D20590_998159FF_7D65D5CB_435822E4_ED25ACA5_D85374DB_2878EC80,
    256'h15160FD1_BD0926F3_04A34357_8A019293_209A57C4_283673A2_F93C31C8_EA92D7D0,
    256'h088D173A_170B67E2_2341DA0C_64240680_38F0458A_6937D820_36F568EC_E66C6C03,
    256'h8E2D53E2_A2E6F03E_C40036D1_D2BE9C6E_A9A3C3E4_28117607_6EA5BE57_04E4C03C,
    256'h562FB15C_9BE14103_92AC518A_13446430_DAFD9F46_30D998F5_24B3D800_A771D960,
    256'hADB58A12_E0130CA2_D047F40A_32952F24_1EA44BDA_E5D65C9F_B5369F63_09C1652A,
    256'h995AC6D8_10B662F0_E42A0BDD_193557C3_BE38F583_B9708337_3156A052_5601DD34,
    256'hD895EC94_49043C93_4DD504F5_683DC0A5_1A569990_12D675BC_C3C0AEB6_3510514F
  };

  // Compile-time random permutation for URND permutation in BN MAC.
  parameter otbn_pkg::bn_mac_urnd_perm_t RndCnstOtbnBnMacUrndPerm = {
    256'hDF27ABC6_483F21A6_4020F79F_8C7C03A2_6FC59296_BA750AD2_BD851AF2_9763150D,
    256'h67F69E71_BE4D9D02_C8B8F187_FB5A4C44_E5E98073_6258D066_1FB616A5_D495CADD,
    256'hD108D7D3_D96ACFC7_FF289981_F4B27782_DAD65E41_E013574A_C9645C06_B951ED35,
    256'h5DFC2D6E_1D248B4B_EFB0F38F_1E0E2EB5_42E23359_45E63E83_FDDCF98E_BCB13161,
    256'h3AECAA37_5F93E398_60D5AD91_A4F0CB6B_2B792A22_0BEB2FAE_9CB77B17_6811ACF8,
    256'h4756B3AF_1CFE8A89_E88D01EE_3D23C23C_A8865269_1843BFEA_78A1C46D_7088057F,
    256'h76129A10_3265BB55_0CC33946_94254EC0_0934CE00_5BA704A3_7ACD2638_36C1E7FA,
    256'hF590A0A9_547E0FE4_DB4914D8_4F53E1DE_3B721B84_6C745029_B407CC7D_2C19309B
  };

  // Compile-time random permutation for URND permutation in MAI.
  parameter otbn_pkg::mai_urnd_perm_t RndCnstOtbnMaiUrndPerm = {
    173'h0D11_1A50C487_98ACC861_7580FA2E_A19C402C_4672F098,
    256'h0C8C0F49_8754A57C_AD2A831A_1F6D8688_68483239_1716292A_537B8D16_C1695D04,
    256'hAE1B760E_4A303F56_1FB5D610_45C91079_02700815_B068933A_4CC80917_8961AC76,
    256'hEF3B1D1F_6974F578_D4140721_5A06D388_2E82A391_C1A8F7A3_1A69056D_153B6AC3,
    256'h554AD540_137CBC0F_1511EA01_714882A9_DFC960B2_E9D7132B_41E3F7E8_0CCEE56F,
    256'hB8C845B3_57056A38_9815B6A5_53069BA0_2A0C4489_C9A60221_024EC997_5D808A86,
    256'h2CDA36CB_6CCFE9F0_E2726D63_4B895AD2_691C0AB0_7F632630_26454468_A0456594,
    256'h94402316_25522904_5E164A6A_447C28EB_09BBA703_ECE7B1C1_577B4902_8C96A8F3,
    256'hFC709D5A_60807167_A0700B1A_0EB36C17_C6C3CC49_5FB342DE_A2C19C55_A88A5DC4,
    256'h6870FA00_35AE6C04_221F8477_89FD2073_5938A6EE_7910BC6C_D65EC204_2D51E4F4,
    256'hAA372595_CB4AD6F1_19BF423E_1A6511D4_FBAA78DD_014095C4_27D18606_4107D665,
    256'hE657C17E_D284BEB0_CBB46A85_CD6E6647_5A09F450_39ED9EC6_BFB96F24_55349041,
    256'h1986590F_46E8C59C_EECC96BD_F08E9515_10A15CA7_17269554_356EE0BF_65530644,
    256'hA2936C01_4D3CD483_0E62DB72_C33B394E_572C75F4_F9D829AB_D4C20C85_53B83775
  };

  // Compile-time random reset value for IMem/DMem scrambling key.
  parameter otp_ctrl_pkg::otbn_key_t RndCnstOtbnOtbnKey = {
    128'hA4FC00E7_ED67286F_31075261_8844D2F8
  };

  // Compile-time random reset value for IMem/DMem scrambling nonce.
  parameter otp_ctrl_pkg::otbn_nonce_t RndCnstOtbnOtbnNonce = {
    64'h1C19255F_E753B799
  };

  ////////////////////////////////////////////
  // keymgr_dpe
  ////////////////////////////////////////////
  // Compile-time random bits for initial LFSR seed
  parameter keymgr_dpe_pkg::lfsr_seed_t RndCnstKeymgrDpeLfsrSeed = {
    64'h5CCB8A2E_EC70F227
  };

  // Compile-time random permutation for LFSR output
  parameter keymgr_dpe_pkg::lfsr_perm_t RndCnstKeymgrDpeLfsrPerm = {
    128'h2F7EFDE6_EADF7311_54A3E18A_9D5BF443,
    256'h827F95AE_A28084D2_35E8F399_BD61F2DA_41758A80_10F31791_91F20D6B_02D8EC11
  };

  // Compile-time random permutation for entropy used in share overriding
  parameter keymgr_dpe_pkg::rand_perm_t RndCnstKeymgrDpeRandPerm = {
    160'hDEA969B1_FC68B1DC_9CC05943_75113E95_46EFA211
  };

  // Compile-time random permutation to select the verified bits of a key share
  parameter keymgr_dpe_pkg::key_perm_t RndCnstKeymgrDpeKeyPerm = {
    256'h1EDD6487_0D02B34B_0873208D_D8BA1BE6_35AF2A78_458CCCD5_B0B58B18_445049DF,
    256'h7A26620A_D0759546_5424745D_AE43E210_ED0071A6_D29257DA_0937852E_C95ADEA4,
    256'hFE4EA07F_6AEAB2D4_3AE852E1_ABC570EC_4FFD33F5_40060EF2_B72C1DC7_1C5E7DC2,
    256'h8859CD04_B41FE5CB_965C4282_F125F472_19BF343C_6EC8DBE0_8EEB3641_07F9D983,
    256'hC3212B7B_BBA7C112_A8E36CAD_BC28D358_B67C23E7_86F04AA3_CAF72922_EFDCAAA1,
    256'h9132AC11_63675580_FA8FC666_D7EEB903_53FB7E48_693FB81A_93779830_F3315B79,
    256'hFC132D81_C09EBD39_51E4943D_179C76F6_163E140F_CF059901_6FC4CE15_68619B97,
    256'h4C840C6B_60BEA59A_4DF86D56_D65FA29D_470B8A2F_E93890FF_9F893BD1_6527A9B1
  };

  // Compile-time random bits for revision seed
  parameter keymgr_dpe_pkg::seed_t RndCnstKeymgrDpeRevisionSeed = {
    256'h26AF7A8A_39C0ABAB_0C85B5E8_378D2A11_3C064F5A_41A1EA07_5E373479_F10676D2
  };

  // Compile-time random bits for software generation seed
  parameter keymgr_dpe_pkg::seed_t RndCnstKeymgrDpeSoftOutputSeed = {
    256'hD5605308_DB83C788_AF48079F_8EB4AC44_85D5A15A_1B779BD2_F7666513_01AECC58
  };

  // Compile-time random bits for hardware generation seed
  parameter keymgr_dpe_pkg::seed_t RndCnstKeymgrDpeHardOutputSeed = {
    256'hC0A236C6_DCFF993B_5A4D7770_88BBDEC2_6E61FFA5_26A98D29_4DBE1E02_492966A4
  };

  // Compile-time random bits for generation seed when aes destination selected
  parameter keymgr_dpe_pkg::seed_t RndCnstKeymgrDpeAesSeed = {
    256'hEC626F2E_A58E8067_57681AD9_5D3E8ADB_129FCB9E_44A7A7DF_136C6AE9_E1BB9556
  };

  // Compile-time random bits for generation seed when kmac destination selected
  parameter keymgr_dpe_pkg::seed_t RndCnstKeymgrDpeKmacSeed = {
    256'h9451EE95_F1474BF2_ADDBC5A6_F9C88EBB_92C553D2_D99DCB39_643C36FA_33491510
  };

  // Compile-time random bits for generation seed when otbn destination selected
  parameter keymgr_dpe_pkg::seed_t RndCnstKeymgrDpeOtbnSeed = {
    256'h2D6B1E7C_7F684A08_B5DF525B_210517E5_FBE16EA2_99E828F7_3F9356E7_654D7EB4
  };

  // Compile-time random bits for generation seed when hmac destination selected
  parameter keymgr_dpe_pkg::seed_t RndCnstKeymgrDpeHmacSeed = {
    256'h1F339A68_9462C069_D10AABF4_4220389E_DD723396_E802923E_DCC19C8A_5E30A9B8
  };

  // Compile-time random bits as a field entropy alternative seed
  parameter keymgr_dpe_pkg::seed_t RndCnstKeymgrDpeFieldEntropySeed = {
    256'hF75D6736_154B3849_B83BAD79_3337C800_9A73BFC8_C6489D7D_C5FE18D9_F300FA8F
  };

  // Compile-time random bits for generation seed when no destination selected
  parameter keymgr_dpe_pkg::seed_t RndCnstKeymgrDpeNoneSeed = {
    256'hE6AED6F3_862D6213_77798B9C_E906A0EA_B58C0145_A589D0B3_92B97CAF_4494D5F5
  };

  ////////////////////////////////////////////
  // csrng
  ////////////////////////////////////////////
  // Compile-time random bits for csrng state group diversification value
  parameter csrng_pkg::cs_keymgr_div_t RndCnstCsrngCsKeymgrDivNonProduction = {
    128'hB7C2F59B_403984AB_ABEC0A72_80AB9D41,
    256'h8FE1DB40_0E1AF4AB_403C81AA_637B88FE_89697F04_B0323F5C_8499A9A9_440B10B8
  };

  // Compile-time random bits for csrng state group diversification value
  parameter csrng_pkg::cs_keymgr_div_t RndCnstCsrngCsKeymgrDivProduction = {
    128'h5FB9D5A8_B16B3EE6_CC2EF871_E2E4527F,
    256'h472CC131_1D88D986_94041A6C_7517001D_61F048E8_C8AD389D_07F7999B_8ED95941
  };

  ////////////////////////////////////////////
  // sram_ctrl_main
  ////////////////////////////////////////////
  // Compile-time random reset value for SRAM scrambling key.
  parameter otp_ctrl_pkg::sram_key_t RndCnstSramCtrlMainSramKey = {
    128'hB53BD0DA_254B4EEF_88E470F9_354363E3
  };

  // Compile-time random reset value for SRAM scrambling nonce.
  parameter otp_ctrl_pkg::sram_nonce_t RndCnstSramCtrlMainSramNonce = {
    128'hDBA87FA9_F6E3B9CB_54335B53_E38B519D
  };

  // Compile-time random bits for initial LFSR seed
  parameter sram_ctrl_pkg::lfsr_seed_t RndCnstSramCtrlMainLfsrSeed = {
    64'hFF9F324F_03BAECEB
  };

  // Compile-time random permutation for LFSR output
  parameter sram_ctrl_pkg::lfsr_perm_t RndCnstSramCtrlMainLfsrPerm = {
    128'hD704286B_72E714A6_21916FF3_F834FAA5,
    256'h4463B957_C88B26C7_C7DE3B9B_478C3EB2_5C139BEA_F0264E82_506C76D3_401974B6
  };

  ////////////////////////////////////////////
  // sram_ctrl_mbox
  ////////////////////////////////////////////
  // Compile-time random reset value for SRAM scrambling key.
  parameter otp_ctrl_pkg::sram_key_t RndCnstSramCtrlMboxSramKey = {
    128'h8F0BEFCE_5E09665E_00FF020C_53ABC6C2
  };

  // Compile-time random reset value for SRAM scrambling nonce.
  parameter otp_ctrl_pkg::sram_nonce_t RndCnstSramCtrlMboxSramNonce = {
    128'h7C48814A_B16DF8A4_661F975B_CA2CDF65
  };

  // Compile-time random bits for initial LFSR seed
  parameter sram_ctrl_pkg::lfsr_seed_t RndCnstSramCtrlMboxLfsrSeed = {
    64'h5F251EF7_1E51ED62
  };

  // Compile-time random permutation for LFSR output
  parameter sram_ctrl_pkg::lfsr_perm_t RndCnstSramCtrlMboxLfsrPerm = {
    128'hFE8F6C6D_9ADC2CD1_DDB8839E_E12C8FAA,
    256'h7266D57E_C3811D3E_862F0232_9B641551_BA281C70_53961ACF_68C45A5D_EF4DF400
  };

  ////////////////////////////////////////////
  // rom_ctrl0
  ////////////////////////////////////////////
  // Fixed nonce used for address / data scrambling
  parameter bit [63:0] RndCnstRomCtrl0ScrNonce = {
    64'h38C9A504_C4714B9B
  };

  // Randomised constant used as a scrambling key for ROM data
  parameter bit [127:0] RndCnstRomCtrl0ScrKey = {
    128'h8AFA73E9_3816BF5E_921475E7_005BC026
  };

  ////////////////////////////////////////////
  // rom_ctrl1
  ////////////////////////////////////////////
  // Fixed nonce used for address / data scrambling
  parameter bit [63:0] RndCnstRomCtrl1ScrNonce = {
    64'h3B499417_5EC32A90
  };

  // Randomised constant used as a scrambling key for ROM data
  parameter bit [127:0] RndCnstRomCtrl1ScrKey = {
    128'h7B61530E_654F5D5C_BCA0E90B_95A7A7C3
  };

  ////////////////////////////////////////////
  // rv_core_ibex
  ////////////////////////////////////////////
  // Default seed of the PRNG used for random instructions.
  parameter ibex_pkg::lfsr_seed_t RndCnstRvCoreIbexLfsrSeed = {
    32'h636D48A3
  };

  // Permutation applied to the LFSR of the PRNG used for random instructions.
  parameter ibex_pkg::lfsr_perm_t RndCnstRvCoreIbexLfsrPerm = {
    160'hDC743E65_35698EE5_5C4C04F1_F5C25D79_684B23C1
  };

  // Default icache scrambling key
  parameter logic [ibex_pkg::SCRAMBLE_KEY_W-1:0] RndCnstRvCoreIbexIbexKey = {
    128'h22A492D2_1906AB61_374780BB_1C992E20
  };

  // Default icache scrambling nonce
  parameter logic [ibex_pkg::SCRAMBLE_NONCE_W-1:0] RndCnstRvCoreIbexIbexNonce = {
    64'h78B98FD0_FC5523D2
  };

endpackage : top_darjeeling_rnd_cnst_pkg
