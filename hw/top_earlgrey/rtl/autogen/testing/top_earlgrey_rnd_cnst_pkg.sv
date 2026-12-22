// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0
//
// ------------------- W A R N I N G: A U T O - G E N E R A T E D   C O D E !! -------------------//
// PLEASE DO NOT HAND-EDIT THIS FILE. IT HAS BEEN AUTO-GENERATED WITH THE FOLLOWING COMMAND:
//
// util/topgen.py -t hw/top_earlgrey/data/top_earlgrey.hjson
//                -o hw/top_earlgrey/
//
// File is generated based on the following seed configuration:
//   hw/top_earlgrey/data/top_earlgrey_seed.testing.hjson


package top_earlgrey_rnd_cnst_pkg;

  ////////////////////////////////////////////
  // otp_ctrl
  ////////////////////////////////////////////
  // Compile-time random bits for initial LFSR seed
  parameter otp_ctrl_top_specific_pkg::lfsr_seed_t RndCnstOtpCtrlLfsrSeed = {
    40'hEB_EA4A3D8F
  };

  // Compile-time random permutation for LFSR output
  parameter otp_ctrl_top_specific_pkg::lfsr_perm_t RndCnstOtpCtrlLfsrPerm = {
    240'h9112_2035C9A7_62158355_B68A2CC1_093A3042_8970147D_24057866_477653D3
  };

  // Compile-time random permutation for scrambling key/nonce register reset value
  parameter otp_ctrl_top_specific_pkg::scrmbl_key_init_t RndCnstOtpCtrlScrmblKeyInit = {
    256'hB6ADB4DD_9D36F352_A54F4F27_0057362B_C95920C5_36A13C3B_8BBD76FA_5EAA92C8
  };

  // Compile-time scrambling key
  parameter otp_ctrl_top_specific_pkg::key_t RndCnstOtpCtrlScrmblKey0 = {
    128'hF9089CF2_787C6C14_B7D1A6C0_618E831F
  };

  // Compile-time scrambling key
  parameter otp_ctrl_top_specific_pkg::key_t RndCnstOtpCtrlScrmblKey1 = {
    128'hC8129E7A_4149BA28_31FE2E9F_B3B2A1D2
  };

  // Compile-time scrambling key
  parameter otp_ctrl_top_specific_pkg::key_t RndCnstOtpCtrlScrmblKey2 = {
    128'h5254F861_BA80F82B_303DA306_35AA3D3A
  };

  // Compile-time scrambling key
  parameter otp_ctrl_top_specific_pkg::key_t RndCnstOtpCtrlScrmblKey3 = {
    128'h87F0D5EE_2B8B9DB7_D82DEDCD_5992C873
  };

  // Compile-time digest const
  parameter otp_ctrl_top_specific_pkg::digest_const_t RndCnstOtpCtrlDigestConst0 = {
    128'h0F7B70F0_CB345C05_EEC8B17C_ECD69840
  };

  // Compile-time digest const
  parameter otp_ctrl_top_specific_pkg::digest_const_t RndCnstOtpCtrlDigestConst1 = {
    128'h21BAC589_DFAD65AC_00077F26_91CA2541
  };

  // Compile-time digest const
  parameter otp_ctrl_top_specific_pkg::digest_const_t RndCnstOtpCtrlDigestConst2 = {
    128'hAE8A6546_F21BC8CF_0FD3E017_1CF89FBB
  };

  // Compile-time digest const
  parameter otp_ctrl_top_specific_pkg::digest_const_t RndCnstOtpCtrlDigestConst3 = {
    128'h7AC55875_1092EBFE_7FB39F49_03AC0EF8
  };

  // Compile-time digest initial vector
  parameter otp_ctrl_top_specific_pkg::digest_iv_t RndCnstOtpCtrlDigestIV0 = {
    64'h952D50C5_1D21F7F8
  };

  // Compile-time digest initial vector
  parameter otp_ctrl_top_specific_pkg::digest_iv_t RndCnstOtpCtrlDigestIV1 = {
    64'h5B3A0CA2_9BB023A1
  };

  // Compile-time digest initial vector
  parameter otp_ctrl_top_specific_pkg::digest_iv_t RndCnstOtpCtrlDigestIV2 = {
    64'h1FFDB94D_43C33BB7
  };

  // Compile-time digest initial vector
  parameter otp_ctrl_top_specific_pkg::digest_iv_t RndCnstOtpCtrlDigestIV3 = {
    64'h6926E445_55B0747B
  };

  // OTP invalid partition default for buffered partitions
  parameter logic [18239:0] RndCnstOtpCtrlPartInvDefault = {
    704'({
      320'h5F9ECE1612DE6FCF215F5CC2AB60A853BE770CFD47428325B5A9D2D6492024081FE53934CAE1D79C,
      384'hA73E019FDF0F217FFD525678046C71F4B2959D9D965AF479EB2533EA295276BB9208B6F0158C37CA6B0F944AD5A2CC42
    }),
    1152'({
      64'h0,
      64'hEFE024E64F7A8DD3,
      384'h568B3882C765E3CEDF7C4775034D3CC5001E1584FFAD542D3849E3836AB57EFAF5869E6FE18E395262997F89191D6F2B,
      384'hFFFEF15C246F62B4CA0C56D51578715AD28D102FC86A79C6F49CFEC2EE84C2C39AE243733A860B9589689D49CA24BE41,
      256'h1657295871E0F57DBABBA5389FF56CE4E1329D01FA1FCF7943D57B9508A9E8D1
    }),
    1024'({
      64'h0,
      64'h4815E26260586270,
      384'hED73C3F084F0183C44DF2B2D84DC3249FBC6048325D4C625ECEEC3C7F48DA8CCDD589F9FA43AABA8DC41C649B2F9DCDA,
      384'h961F74D1EF05954A802A757289ECB968D6DFA79E839B863C691CD750D105D75C8F08D1BDF01BC57AFF34AA4E703FA00F,
      128'h37821F53C04F3AC5AD38AC646B008807
    }),
    768'({
      64'h0,
      64'hFE1E061CCA6D3899,
      128'h3325E3EE89E068352902BF3E572C2F7F,
      256'hE916298A0649A9A3F635DA665461FD9C56614CE9709298C27140B30AC91EDD6F,
      256'h4EAE10416F98EE7B793BC40A017D736A54A4A529013A6D3C39BE97BA62B589B9
    }),
    384'({
      64'h0,
      64'hCAE7A4C6DB47FF04,
      128'h64B635C7E0CAEE329DDF84E9BA7366CE,
      128'h9868385384916566880F161290B0A446
    }),
    128'({
      64'h206892C3723DA476,
      48'h0, // unallocated space
      8'h69,
      8'h69
    }),
    64'({
      64'h0 // unallocated space
    }),
    576'({
      64'hD62FD2D6F44672C3,
      256'h49ED0676AB1F6572524428A0879D484BC73FF007467C44C76F4B377799D1370,
      256'h74213FA290F7E13E7B043E2CC06839DB175F8287DD7E95A4D3C1C4A25C32887E
    }),
    64'({
      64'h0 // unallocated space
    }),
    320'({
      64'h5CE47FE5C13D03F3,
      32'h0,
      32'h0,
      32'h0,
      32'h0,
      32'h0,
      32'h0,
      32'h0,
      32'h0
    }),
    64'({
      64'h0 // unallocated space
    }),
    3776'({
      64'h3D290F7CD1014763,
      256'h0,
      32'h0,
      256'h0,
      32'h0,
      32'h0,
      256'h0,
      32'h0,
      32'h0,
      256'h0,
      32'h0,
      32'h0,
      256'h0,
      32'h0,
      512'h0,
      32'h0,
      512'h0,
      32'h0,
      512'h0,
      32'h0,
      512'h0,
      32'h0
    }),
    5376'({
      64'hD854345D43D7963A,
      32'h0, // unallocated space
      672'h0,
      32'h0,
      32'h0,
      32'h0,
      32'h0,
      32'h0,
      96'h0,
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
      512'h0,
      128'h0,
      128'h0,
      512'h0,
      2560'h0,
      32'h0,
      32'h0,
      32'h0,
      32'h0
    }),
    3328'({
      64'h364B7D4E6F07F89A,
      32'h0, // unallocated space
      32'h0,
      32'h0,
      32'h0,
      32'h0,
      384'h0,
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
      32'h0,
      32'h0,
      32'h0,
      32'h0,
      32'h0,
      32'h0,
      1728'h0
    }),
    512'({
      64'hEE59F638FB0662A2,
      448'h0
    })
  };

  ////////////////////////////////////////////
  // lc_ctrl
  ////////////////////////////////////////////
  // Diversification value used for all invalid life cycle states.
  parameter lc_ctrl_pkg::lc_keymgr_div_t RndCnstLcCtrlLcKeymgrDivInvalid = {
    128'h1673C10D_8AF8A232_F322B00B_1B8203AD
  };

  // Diversification value used for the TEST_UNLOCKED* life cycle states.
  parameter lc_ctrl_pkg::lc_keymgr_div_t RndCnstLcCtrlLcKeymgrDivTestUnlocked = {
    128'h7A9C20C3_A078F2BC_02C766FF_863C5EC9
  };

  // Diversification value used for the DEV life cycle state.
  parameter lc_ctrl_pkg::lc_keymgr_div_t RndCnstLcCtrlLcKeymgrDivDev = {
    128'h01E08C14_56D248AF_B3C633F1_B7701F34
  };

  // Diversification value used for the PROD/PROD_END life cycle states.
  parameter lc_ctrl_pkg::lc_keymgr_div_t RndCnstLcCtrlLcKeymgrDivProduction = {
    128'h61F83DCE_4AB614AC_8E59659F_6157848D
  };

  // Diversification value used for the RMA life cycle state.
  parameter lc_ctrl_pkg::lc_keymgr_div_t RndCnstLcCtrlLcKeymgrDivRma = {
    128'h28230825_0BF69FA7_43F41AC8_7601D517
  };

  // Compile-time random bits used for invalid tokens in the token mux
  parameter lc_ctrl_pkg::lc_token_mux_t RndCnstLcCtrlInvalidTokens = {
    256'h31193393_BAC80958_B67F7341_4B704010_AA9EE4F4_F97209E1_802EE641_05F41824,
    256'h6D4E7B71_E95DEDE4_150AE05C_E5DC2E32_8C4A43DF_803DA84D_323080BE_CCCC84F9,
    256'hDDB7C506_ECF24456_6AB85F4D_A3D80221_B906BE58_75543B38_E16B23F2_535A9B5C,
    256'h4D18CD3A_32777CF6_2B7E1912_ABDE6A98_8825E405_FFEEADCB_17A19CC2_F68935AE
  };

  ////////////////////////////////////////////
  // alert_handler
  ////////////////////////////////////////////
  // Compile-time random bits for initial LFSR seed
  parameter alert_handler_pkg::lfsr_seed_t RndCnstAlertHandlerLfsrSeed = {
    32'h809E2713
  };

  // Compile-time random permutation for LFSR output
  parameter alert_handler_pkg::lfsr_perm_t RndCnstAlertHandlerLfsrPerm = {
    160'h6F31A79B_651AA296_7855EADD_F3CA08B5_32098497
  };

  ////////////////////////////////////////////
  // sram_ctrl_ret
  ////////////////////////////////////////////
  // Compile-time random reset value for SRAM scrambling key.
  parameter otp_ctrl_pkg::sram_key_t RndCnstSramCtrlRetSramKey = {
    128'h1387D30D_E5FBE3D6_A294D164_C2DBB765
  };

  // Compile-time random reset value for SRAM scrambling nonce.
  parameter otp_ctrl_pkg::sram_nonce_t RndCnstSramCtrlRetSramNonce = {
    128'hB92D9CFD_81F3B0D7_151F4AE3_929A4D7C
  };

  // Compile-time random bits for initial LFSR seed
  parameter sram_ctrl_pkg::lfsr_seed_t RndCnstSramCtrlRetLfsrSeed = {
    64'h630F53C5_9E65A816
  };

  // Compile-time random permutation for LFSR output
  parameter sram_ctrl_pkg::lfsr_perm_t RndCnstSramCtrlRetLfsrPerm = {
    128'h2EB843E9_DD51EDFF_4569BAB1_C3E958DA,
    256'h4A02299D_CD3C7E60_0675AC8C_912E7175_2D9AFF08_89333857_F48019EA_503B3CB4
  };

  ////////////////////////////////////////////
  // rram_ctrl
  ////////////////////////////////////////////
  // Compile-time random bits for default address key
  parameter rram_ctrl_pkg::rram_key_t RndCnstRramCtrlAddrKey = {
    128'h2DE2836E_EDC72651_B3DD41A6_0E9C3BFC
  };

  // Compile-time random bits for default data key
  parameter rram_ctrl_pkg::rram_key_t RndCnstRramCtrlDataKey = {
    128'h126B8483_3536BA5F_65ABC826_036C24BC
  };

  // Compile-time random bits for default seeds
  parameter rram_ctrl_pkg::all_seeds_t RndCnstRramCtrlAllSeeds = {
    256'h41833C3F_A66348CF_113C6F10_19B3C37F_AD1B4170_49934D30_095BA42B_8378F604,
    256'h0B2E5FB9_6D17672C_30AFE945_464CB314_BFB5BDFD_34794F05_85EE9837_0C4E3B72
  };

  // Compile-time random bits for initial LFSR seed
  parameter rram_ctrl_pkg::lfsr_seed_t RndCnstRramCtrlLfsrSeed = {
    64'hE289C926_3FCA5148
  };

  // Compile-time random permutation for LFSR output
  parameter rram_ctrl_pkg::lfsr_perm_t RndCnstRramCtrlLfsrPerm = {
    128'hF8CA1872_24E6A6D6_63436078_E4E4B4FD,
    256'h4F1F3DED_7297A764_6A05A754_8AD76C23_7D2D1870_1EF100EC_916AB832_B3C6CDC6
  };

  ////////////////////////////////////////////
  // aes
  ////////////////////////////////////////////
  // Default seed of the PRNG used for register clearing.
  parameter aes_pkg::clearing_lfsr_seed_t RndCnstAesClearingLfsrSeed = {
    64'h2BD1895F_2037BA9B
  };

  // Permutation applied to the LFSR of the PRNG used for clearing.
  parameter aes_pkg::clearing_lfsr_perm_t RndCnstAesClearingLfsrPerm = {
    128'h26D3F9CE_8CA6DD85_4659214C_648F290D,
    256'h07D490AF_4DC1B467_B3E12A5C_1ADE38B0_351DDE2F_863C74DB_AEDA82E4_FF725882
  };

  // Permutation applied to the clearing PRNG output for clearing the second share of registers.
  parameter aes_pkg::clearing_lfsr_perm_t RndCnstAesClearingSharePerm = {
    128'hD4832069_2AC157A8_9B3535BE_C05A04E5,
    256'h919E8C06_29C6D0E5_7CE2FFE3_CCFD74F0_915F6250_2B786AB2_4D2F9F21_DCBA6ED4
  };

  // Default seed of the PRNG used for masking.
  parameter aes_pkg::masking_lfsr_seed_t RndCnstAesMaskingLfsrSeed = {
    32'hA23994A8,
    256'h82C6E9CD_5E6155B7_3993B6C9_5579A2F8_A22B9C8F_33E8213C_9380CE48_CCCBC2F3
  };

  // Permutation applied to the output of the PRNG used for masking.
  parameter aes_pkg::masking_lfsr_perm_t RndCnstAesMaskingLfsrPerm = {
    256'h7F0F9B46_6C5B5C08_908E6675_2B91169F_22137442_9A674334_076F371B_8B487C8F,
    256'h1949243E_1D6E2F4B_30362320_5F032D35_82253945_6D3B5596_61879D89_1A2E4728,
    256'h58808D60_21385E77_780C1163_62526A44_2C514E8A_998C0A10_813D9C69_506B4C41,
    256'h2A059E0E_71170479_091C2618_313F1F70_5D400283_06922912_730D8457_93535A14,
    256'h01689576_3A640B56_7D7B3359_9465277A_15004A98_721E327E_97864F4D_85883C54
  };

  ////////////////////////////////////////////
  // kmac
  ////////////////////////////////////////////
  // Compile-time random data for PRNG default seed
  parameter kmac_pkg::lfsr_seed_t RndCnstKmacLfsrSeed = {
    32'h428C135D,
    256'hC765A78B_88C14E9D_EF627503_4642F72C_62710E01_3A81780C_E8F16467_ECEAB5D0
  };

  // Compile-time random permutation for PRNG output
  parameter kmac_pkg::lfsr_perm_t RndCnstKmacLfsrPerm = {
    64'h2ED0E2E5_4AA2AEB7,
    256'h12E538DE_32530972_D9F18287_8E9BB81E_5B6D615C_3A9F892B_E9221710_ADD21AC2,
    256'h7DAF90CA_62BCC4D3_F902A5DE_44A4C162_D13A62E8_6A94C3D8_0D9D9882_491B6B51,
    256'hD68C9F68_09A03144_665E24E4_ECB555E6_A5A12114_68941B42_A3780950_1B1A74B6,
    256'h9645C430_CEE74DC1_11101F08_E8E1E097_3C28C1D0_016389DA_3E9C132A_CC7514AA,
    256'hE334CC6B_BA8701B4_B0A987F3_CEBD4F60_A7603B7F_60CC3E4A_AC5C1559_081A928A,
    256'hF15C1BE9_1A68F1B9_93557446_AFC39179_C33D1EF3_24CB6E88_8A7A9D0C_259996CD,
    256'h94903669_955FA79B_F70BA9C6_19F80B71_CC072512_741FB63D_0FAE1492_863B6701,
    256'hA5080660_1BE12136_870523ED_7C9A8DA3_78770BC5_A8BED933_66B6BC7D_BDA29775,
    256'hF186CAF5_22901E8C_4AD83E1C_5AB01DB0_765873CB_199C2A12_81B79840_2202DC9F,
    256'hD2A49254_64CA6945_0D8ACBFC_4E88A0AC_4B40DD3B_8EA42618_92EB25FE_ED650543,
    256'hBD819A21_65BD733A_E23645B4_B3AD464B_1760E662_383D1A67_495DB273_AFA6627A,
    256'h5D98A97D_0618CB7B_A613A15E_B2F16E48_65607286_2307C2EA_47339612_703C6BA3,
    256'h61F8AD38_0B50C67D_0BA7553D_A617D6A9_0DCDC10D_C8CA4009_C8550DED_6B15A000,
    256'h37806B43_4551782F_E1918294_3037F0D9_C153E3FE_D67593F6_24BD3548_D3415253,
    256'hABB5B2A9_99E0E9ED_C8165B37_E31F37E4_40FC5D32_227172B9_C51D76D8_1358E1D1,
    256'h98E41615_90552E1C_B0856C0A_C56C19BE_A45EC058_66217E6C_C125695C_177976BA,
    256'hB00264AC_22C68367_6838992B_33F2C7B8_61403D54_81A60BD0_535B5A58_6AEEB225,
    256'h576ED259_1624320D_242AA1CE_49225652_A0989731_67714BA4_8C58FD22_7C28B229,
    256'h205E855A_B9A46881_782CAC8D_0217A809_754916FC_653185B1_394D4944_73597D82,
    256'h4C754CD8_71680204_B2749728_E5C65001_E700B4AB_EA89609E_28D684F1_45144A71,
    256'h5DF25D25_3B7E0855_6CA7B2C5_B0E35618_248B08BA_24D37A4E_2BC9F3BE_06E3E0C3,
    256'h88B070AA_73B88AB7_85979689_913CA5C3_4D23B456_B45664D1_0477AA50_A2B5899B,
    256'h825932BD_6B0BF075_659781EF_1E9F0C26_124D9C4C_F80DCF8C_4BE8E1BD_BBCE85E4,
    256'h4AC6F0C2_C61F479E_80B2840E_841908E6_35D9BC71_07A82051_42A29798_5750932D,
    256'hA630A4F7_7BACF12C_1670A4E0_43004569_92918C8A_825B8D5F_010E945A_2D0D003C,
    256'h60DB74E8_D0D53A35_0A2AB567_7F93019E_FF5D5907_DEECC08F_54655749_DE6C40AA,
    256'h0B4F93E9_18676DB7_E9104451_F2BA108F_5F4B6A83_9BA9B6C6_3C9B4E7B_62DE21C2,
    256'h03971291_54140269_4980E8C1_1A810124_2E939188_2B92D380_1D118AE0_51C18C07,
    256'h11386CB1_01581E5F_5BDC9B9B_24C79EC9_0ADCA4BD_6BB19A8B_ED058BA2_89E06806,
    256'h5384B0FD_5C531022_41332D74_8D0123D6_03284563_53B20DBC_93EF1A8F_06BC1CC8,
    256'h82942561_22CE1E9D_CA97960F_844141D8_1D6E51CA_559E77DF_FC28B8A0_672ADE3E
  };

  // Compile-time random data for PRNG buffer default seed
  parameter kmac_pkg::buffer_lfsr_seed_t RndCnstKmacBufferLfsrSeed = {
    32'hA8486FA7,
    256'hD13E82A2_52D56AC4_C37DF97D_96BD9A54_9C12F213_8291BEC0_06FDEDCB_648F9FE8,
    256'h2873A1C4_FEBDD5EA_4F18571C_7261C44A_DEABCDD2_137596B8_154327C7_798E9888,
    256'h7B8B5CC3_F7A23850_BFB929F8_E7079EB8_BD8D4587_9E47B707_00E0ADE7_F9F8A5D1
  };

  // Compile-time random permutation for LFSR Message output
  parameter kmac_pkg::msg_perm_t RndCnstKmacMsgPerm = {
    128'hB0064AD9_A8B80CDA_3B9BE8F1_A64B891D,
    256'h3B545812_1B9F7AB4_0B3BE146_5FC4EBCE_505723C6_7B02DC7D_D485817F_6B60CD4E
  };

  ////////////////////////////////////////////
  // otbn
  ////////////////////////////////////////////
  // Default seed of the PRNG used for URND.
  parameter otbn_pkg::urnd_prng_seed_t RndCnstOtbnUrndPrngSeed = {
    32'hCCC328B1,
    256'hEEC36D67_C36FDF09_B0E7D906_932C6FF2_BFA95931_1B9CA777_FDA4EDF5_EA8FD578
  };

  // Compile-time random permutation applied to the primary URND output, directly after the PRNG and before it is distributed to the rest of the design.
  parameter otbn_pkg::urnd_perm_t RndCnstOtbnUrndPerm = {
    173'h0AB9_080DE174_68A01AB2_F1A98180_7A42DDC9_69366414,
    256'h367E0643_9B2099A1_11E8DB5E_102E028A_D5A26D76_0C049BA4_51E42AC3_13463813,
    256'hE77A8329_A4137F99_8D2E803D_30727B2C_BB4F008A_94FE8246_5C33D734_816571B9,
    256'h1D6B5AE5_663AF3F6_0E711A5A_5A93D1F4_8949257B_60C535B0_CBCB0584_94296849,
    256'h51DA1842_9A8085CB_CA089186_C09E5D27_59B067C8_6AAC234C_071C7739_1972CAAA,
    256'h089BA6B2_C1BCC9DC_E2A8A3CB_E818F444_010245D5_414CE65B_DE9EEF82_5D56A42B,
    256'hDA9E0738_00DFA62F_E15D1E4E_5D3AAD2F_F168E09E_3126AC60_2F16AA48_A938929B,
    256'hA511CBE5_3126A76D_219F2866_584A1CDF_3394BC56_73E4D834_0A1E26B6_200C5760,
    256'hB9EAB646_888B4E76_0855B572_44DBEAE4_7A515E16_1619009D_4C21C02D_596E9C8C,
    256'h58E6458D_1509443B_5387ABDA_3052C68A_7E464FA2_4513CD22_82759055_C999243C,
    256'hC4558BBE_0E6FAA04_ED60E93F_D641E365_1ADD066D_0E9C0200_E0359AE3_30294B8A,
    256'hC882D9E5_8CC8735E_8092A3A5_918853AA_4E8B0482_746E3E26_6BDB0D11_469CF0A0,
    256'h541857CD_4A96837C_D8BF882A_2FB204B1_30663FB1_2C89E258_6929BCE4_72A865B6,
    256'h7105F1F7_08A6B263_4AF61D74_E51528AB_4CF79485_2C5E975D_E05C22D0_F9AE183A
  };

  // Compile-time random permutation for URND permutation in BN MAC.
  parameter otbn_pkg::bn_mac_urnd_perm_t RndCnstOtbnBnMacUrndPerm = {
    256'hC2E7C1C9_D9A9FAA5_F20BD0B2_0123F120_EEFDBB21_0CF96C86_8445A459_B34667AA,
    256'h5E8556F3_A0CD9D10_54E4EB94_0A5887BF_B5653351_DAFE5A26_628C032E_66A77041,
    256'h05FB254E_353C4B7D_0834E090_82AF8FDC_EAC37E40_DDA26A31_7F9EF7CA_8B1B69C6,
    256'h1EC75597_6F1C0238_FFE3ABFC_7BC589AC_B67AE6CB_CC471D3B_F5EF5722_9F28808E,
    256'hEC04D275_5BD5A62C_952D2B42_721274E2_9B140F11_30D8B906_24ED3952_6DD1F481,
    256'h2F881F32_9313294F_443DC4C8_1A434ACE_09D7A38A_3677E8BA_68497818_19D4A83A,
    256'hB4500DBD_F015DFB8_AE643716_96A19973_61E55F9C_7CE9836B_534CBE27_5D488D60,
    256'hBCDE5C92_CFF8DB3E_C091B0D6_9A636E79_98B7B100_0E07E171_F6174D3F_76D3AD2A
  };

  // Compile-time random permutation for URND permutation in MAI.
  parameter otbn_pkg::mai_urnd_perm_t RndCnstOtbnMaiUrndPerm = {
    173'h0D73_75D16761_4EB1A74D_289C55C7_11162156_411B4522,
    256'h4B3755C3_E96CB3DA_01F36B26_C79B0FE8_C8D536E5_91B85FF4_5675E873_6D3D4A0A,
    256'hA9453A4E_5EE80C96_252AA085_7499055F_D6DBE8A3_B265B903_0410DD44_66D4C12F,
    256'h00C1B407_A7778D65_867C1F2B_2FC862CB_B800319A_A61B2C74_1D2814FB_00B46F13,
    256'hC121851E_14A686C0_F14B1CD0_08B0AC3A_D5C7401B_B618549B_1F5C9821_510A389F,
    256'hAA5CCCB7_D8351D0E_67A1570F_D409C9E2_4CA04A8A_2BE5779C_74561541_40949171,
    256'hB13A245C_66C39BD8_00F1D40A_7FAD482E_C6D0139C_E0BD225B_A122062A_9AAB5650,
    256'hAB5228B3_9CB0C73D_4D42DDF6_F05AA634_72280BE8_D2486858_191BAF35_29CB40D2,
    256'h3AD90833_049F92E6_13307162_388CE632_DA609A64_2107862F_6F646D4A_672BA0B9,
    256'h9E490A7A_205D0432_306F951B_487C0CB5_5BAC5EB8_1B805D3D_777D488C_164519A2,
    256'hEA251FDA_AF26C1D8_F04EF469_91614F7A_23556D66_67B20D4B_E205C426_222F8257,
    256'h1388F96D_4ADD2EB2_A8630B2A_E918E06B_54E7E531_6BF4905E_8811D804_B952A0A2,
    256'h23291689_E3A515C8_F2DB5E0D_CC521B02_BC1B570E_1AE2C417_12E60289_25249393,
    256'hBA83A502_C493D246_81D24A59_097F5DBE_0DEC934D_9C64F076_4F81C56C_241E3029
  };

  // Compile-time random reset value for IMem/DMem scrambling key.
  parameter otp_ctrl_pkg::otbn_key_t RndCnstOtbnOtbnKey = {
    128'hAFFA2BFF_92B10DC6_E323AFFD_519436E0
  };

  // Compile-time random reset value for IMem/DMem scrambling nonce.
  parameter otp_ctrl_pkg::otbn_nonce_t RndCnstOtbnOtbnNonce = {
    64'h0287ACA5_07D0D167
  };

  ////////////////////////////////////////////
  // keymgr_dpe
  ////////////////////////////////////////////
  // Compile-time random bits for initial LFSR seed
  parameter keymgr_dpe_pkg::lfsr_seed_t RndCnstKeymgrDpeLfsrSeed = {
    64'hBC3FEDFD_7B457A92
  };

  // Compile-time random permutation for LFSR output
  parameter keymgr_dpe_pkg::lfsr_perm_t RndCnstKeymgrDpeLfsrPerm = {
    128'h79BD4A72_D43777E3_FFD994FB_600BEB14,
    256'h85169173_01868CA5_B8B7F4F2_3544E332_70352F42_183C6938_76A04629_FAE6CAA6
  };

  // Compile-time random permutation for entropy used in share overriding
  parameter keymgr_dpe_pkg::rand_perm_t RndCnstKeymgrDpeRandPerm = {
    160'h5F053F1E_EC921E14_BAB96DB1_02455B01_B5FED0A3
  };

  // Compile-time random permutation to select the verified bits of a key share
  parameter keymgr_dpe_pkg::key_perm_t RndCnstKeymgrDpeKeyPerm = {
    256'h11A5DA84_33A3DDEA_1A91D1CF_C471C2D8_1F2680F4_3264A02D_0F7DAC36_8F057B95,
    256'h2A780C1E_6EC82024_B12227AD_45BFB85C_F1E555CC_25532951_C3FA1B8D_1583EBF3,
    256'h99B6508C_A2A74990_E12BD0C0_ABF9FC5B_52DE44B3_670018D7_4674F2CE_3154D3C1,
    256'h0A7E062E_887F869D_ED483F4C_AAFE3861_D96F92E0_DB9394E2_85DF40A8_9F0201EF,
    256'h8B12EE16_6268A1C7_39CD4D60_21B4E870_69BC234B_E4984309_65471CF6_13FD0EA4,
    256'hBB8719D6_596AE9B7_1081669A_037228AF_5A6B5FC6_5E348963_A65607E3_75F56D08,
    256'h0D97F876_8AC5171D_3C354A9C_2C96BDCB_4E7A573A_3E8E7904_B0ECBE9B_3B9E82D4,
    256'hBACA587C_4FFF6CF7_E7F0D577_C914B95D_42FB2FB2_DC3D0BAE_E6D2B537_3073A941
  };

  // Compile-time random bits for revision seed
  parameter keymgr_dpe_pkg::seed_t RndCnstKeymgrDpeRevisionSeed = {
    256'hC6A59052_0204D8DC_5FD0C2A2_23C73AC4_FC2C494D_8E922CF0_0C65FD44_A28C539C
  };

  // Compile-time random bits for software generation seed
  parameter keymgr_dpe_pkg::seed_t RndCnstKeymgrDpeSoftOutputSeed = {
    256'hE90990AE_0940EB31_94B6C0C5_75FEEB7E_8DD8C770_889A3866_C486872A_BD42EB3A
  };

  // Compile-time random bits for hardware generation seed
  parameter keymgr_dpe_pkg::seed_t RndCnstKeymgrDpeHardOutputSeed = {
    256'hC55A9A78_A6F7C582_2636C61E_2D8B37A5_F35846E8_F78CE859_B003C2AA_BF59DE30
  };

  // Compile-time random bits for generation seed when aes destination selected
  parameter keymgr_dpe_pkg::seed_t RndCnstKeymgrDpeAesSeed = {
    256'h51EA1049_A96C2C73_5DB0FA1F_00019527_A00F3645_282D8F90_4A589AD7_FDC8B99C
  };

  // Compile-time random bits for generation seed when kmac destination selected
  parameter keymgr_dpe_pkg::seed_t RndCnstKeymgrDpeKmacSeed = {
    256'hB581A289_6DCDD661_E1463A84_1CE672DC_A6AD147D_8B635632_D7B26A48_5A01C1CA
  };

  // Compile-time random bits for generation seed when otbn destination selected
  parameter keymgr_dpe_pkg::seed_t RndCnstKeymgrDpeOtbnSeed = {
    256'hE46B23DE_A8EBE876_08CC2A5C_A5B64184_D0A48E59_4AF1BCCC_B8077996_5E3CC90E
  };

  // Compile-time random bits for generation seed when hmac destination selected
  parameter keymgr_dpe_pkg::seed_t RndCnstKeymgrDpeHmacSeed = {
    256'hAD1048AC_BC243D70_96495585_B6B140ED_5DCC7C64_E9AF5E4C_B6366DB3_F236F5FA
  };

  // Compile-time random bits as a field entropy alternative seed
  parameter keymgr_dpe_pkg::seed_t RndCnstKeymgrDpeFieldEntropySeed = {
    256'hEEA8EB26_A82961C2_10596C80_95021537_61804557_43A57D11_08CA7909_2BDED040
  };

  // Compile-time random bits for generation seed when no destination selected
  parameter keymgr_dpe_pkg::seed_t RndCnstKeymgrDpeNoneSeed = {
    256'h9AA4430B_9B6BD192_301E5B43_B2C353D3_28D7EA7B_207F4918_7DCD5F51_3E55311F
  };

  ////////////////////////////////////////////
  // csrng
  ////////////////////////////////////////////
  // Compile-time random bits for csrng state group diversification value
  parameter csrng_pkg::cs_keymgr_div_t RndCnstCsrngCsKeymgrDivNonProduction = {
    128'hE3C10737_A67B1BC0_DF03D487_B6210EE2,
    256'h3C55E945_FD3621EA_CBB59B12_8DB91926_18DC9946_AFC8FC68_DC23AEE9_4B1D0793
  };

  // Compile-time random bits for csrng state group diversification value
  parameter csrng_pkg::cs_keymgr_div_t RndCnstCsrngCsKeymgrDivProduction = {
    128'h85F6E295_B60AC739_64B577B3_0F6ECED4,
    256'hE0D556F1_B1FAE355_3673CD1D_DA98CD02_B4F5BBE1_DF5504B3_361E48A3_1183BF82
  };

  ////////////////////////////////////////////
  // sram_ctrl_main
  ////////////////////////////////////////////
  // Compile-time random reset value for SRAM scrambling key.
  parameter otp_ctrl_pkg::sram_key_t RndCnstSramCtrlMainSramKey = {
    128'h834AD866_42A96291_04D86931_20B976DF
  };

  // Compile-time random reset value for SRAM scrambling nonce.
  parameter otp_ctrl_pkg::sram_nonce_t RndCnstSramCtrlMainSramNonce = {
    128'hD4E174FB_B169DA08_C57A7841_2A5FADEA
  };

  // Compile-time random bits for initial LFSR seed
  parameter sram_ctrl_pkg::lfsr_seed_t RndCnstSramCtrlMainLfsrSeed = {
    64'h9D95BEE7_B50A5FC3
  };

  // Compile-time random permutation for LFSR output
  parameter sram_ctrl_pkg::lfsr_perm_t RndCnstSramCtrlMainLfsrPerm = {
    128'h82B00623_C3A45073_D38D1350_1706217D,
    256'hEBBA96A9_B7A6FB3F_D4A3044B_9CB855DD_9B696EFE_64B897A0_1F71D33B_67242703
  };

  ////////////////////////////////////////////
  // sram_ctrl_sec
  ////////////////////////////////////////////
  // Compile-time random reset value for SRAM scrambling key.
  parameter otp_ctrl_pkg::sram_key_t RndCnstSramCtrlSecSramKey = {
    128'hBB0F732F_EDAC7283_3A166F86_BB5EB14A
  };

  // Compile-time random reset value for SRAM scrambling nonce.
  parameter otp_ctrl_pkg::sram_nonce_t RndCnstSramCtrlSecSramNonce = {
    128'hAFEB39C5_2E950ED8_52B739B4_4672B7AB
  };

  // Compile-time random bits for initial LFSR seed
  parameter sram_ctrl_pkg::lfsr_seed_t RndCnstSramCtrlSecLfsrSeed = {
    64'h19DACF33_0F429377
  };

  // Compile-time random permutation for LFSR output
  parameter sram_ctrl_pkg::lfsr_perm_t RndCnstSramCtrlSecLfsrPerm = {
    128'h0331D368_2F44E25A_61051EA6_C1EB5B1B,
    256'hEDCCEC96_48FD59F1_7542AA38_F0D08358_EEC97BFC_2F66167D_C179A2C4_A4D0D8AB
  };

  ////////////////////////////////////////////
  // rom_ctrl
  ////////////////////////////////////////////
  // Fixed nonce used for address / data scrambling
  parameter bit [63:0] RndCnstRomCtrlScrNonce = {
    64'hA3D693B6_16C7CC4E
  };

  // Randomised constant used as a scrambling key for ROM data
  parameter bit [127:0] RndCnstRomCtrlScrKey = {
    128'h6B2F2276_88FD8E75_6D7ADE57_BA05963D
  };

  ////////////////////////////////////////////
  // rv_core_ibex
  ////////////////////////////////////////////
  // Default seed of the PRNG used for random instructions.
  parameter ibex_pkg::lfsr_seed_t RndCnstRvCoreIbexLfsrSeed = {
    32'h09A18F58
  };

  // Permutation applied to the LFSR of the PRNG used for random instructions.
  parameter ibex_pkg::lfsr_perm_t RndCnstRvCoreIbexLfsrPerm = {
    160'hCF26CE90_D88EF520_3EE1415D_F3F8551D_2CD82D49
  };

  // Default icache scrambling key
  parameter logic [ibex_pkg::SCRAMBLE_KEY_W-1:0] RndCnstRvCoreIbexIbexKey = {
    128'h5C1A06A7_3B554CA8_08229DAB_A1166A46
  };

  // Default icache scrambling nonce
  parameter logic [ibex_pkg::SCRAMBLE_NONCE_W-1:0] RndCnstRvCoreIbexIbexNonce = {
    64'hA09E17C0_8FF6C3A1
  };

  ////////////////////////////////////////////
  // sram_ctrl_meta
  ////////////////////////////////////////////
  // Compile-time random reset value for SRAM scrambling key.
  parameter otp_ctrl_pkg::sram_key_t RndCnstSramCtrlMetaSramKey = {
    128'h8DBDD8E8_8BB878A7_B07D893C_29CAF6EC
  };

  // Compile-time random reset value for SRAM scrambling nonce.
  parameter otp_ctrl_pkg::sram_nonce_t RndCnstSramCtrlMetaSramNonce = {
    128'h0171520F_9EC3E235_446E3A7D_C63B76DB
  };

  // Compile-time random bits for initial LFSR seed
  parameter sram_ctrl_pkg::lfsr_seed_t RndCnstSramCtrlMetaLfsrSeed = {
    64'h51B50A27_C92CED5F
  };

  // Compile-time random permutation for LFSR output
  parameter sram_ctrl_pkg::lfsr_perm_t RndCnstSramCtrlMetaLfsrPerm = {
    128'h3455B81A_227F63C9_C7EEC384_C0B02FF8,
    256'h1A685332_B65FA66D_80C8F4D5_B4E5DE4A_D2F79BA6_3EA79C41_F232C617_5155A083
  };

endpackage : top_earlgrey_rnd_cnst_pkg
