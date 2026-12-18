// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0
//
// Keymgr_dpe Package
//

package keymgr_dpe_pkg;

  ///////////////////////////////////////
  // Keymgr_dpe: parameters & typedefs //
  ///////////////////////////////////////

  // Chip Device ID
  parameter int DeviceIdWidth         = 256;
  typedef logic [DeviceIdWidth-1:0]   keymgr_dpe_device_id_t;
  // Number of shares for all keys
  parameter int Shares                = 2;
  // Width of internal keys inside the keymgr dpe
  parameter int InternalKeyWidth      = 384;
  // Width of sideload key (consumed by AES / KMAC)
  parameter int HwKeyWidth            = 256;
  // Width of wide sideload key (consumed by OTBN / HMAC)
  parameter int WideHwKeyWidth        = 512;
  // Width of the different input seeds (creator seed, owner seed)
  parameter int SeedWidth             = 256;
  // Key version length
  parameter int KeyVersionWidth       = 32;
  // Data width of KMAC interface
  parameter int KmacDataIfWidth       = 64;
  // Width of SW binding value
  parameter int SwBindingWidth        = 32 * keymgr_dpe_reg_pkg::NumSwBindingReg;
  // Width calculations
  // These are the largest calculations in use across all stages
  parameter int IdDataWidth           = SeedWidth;
  // key version + salt + key ID + constant
  parameter int GenDataWidth          = 32 + 32 * keymgr_dpe_reg_pkg::NumSaltReg + SeedWidth*2;
  // Max Payload Width to derivation function
  // see security strength description https://keccak.team/keccak.html
  // The max width here is chosen arbitrarily to ensure we do not get out of hand.
  // Since KMAC is a MAC operation, the data can be as long as we need.
  parameter int KDFMaxWidth           = 1984;
  // KDF engine selection
  typedef enum logic [1:0] {
    KdfEngineKmac = 0,
    KdfEngineOtbn = 1,
    KdfEngineBoth = 2
  } kdf_engine_sel_e;


  /////////////////////////////////////
  // Keymgr_dpe: Operations & Policy //
  /////////////////////////////////////

  // Enumeration for operation
  typedef enum logic [2:0] {
    OpDpeAdvance              = 0,
    OpDpeErase                = 1,
    OpDpeGenSwOut             = 2,
    OpDpeGenHwOut             = 3,
    OpDpeDisable              = 4,
    OpDpeLoadRootKey          = 5,
    OpDpeLoadSecondaryRootKey = 6
  } keymgr_dpe_ops_e;

  // Enumeration for operation status
  typedef enum logic [1:0] {
    OpIdle        = 0,
    OpWip         = 1,
    OpDoneSuccess = 2,
    OpDoneFail    = 3
  } keymgr_dpe_op_status_e;

  typedef struct packed {
    logic allow_keygen;
    logic retain_parent;
    logic exportable;
    logic allow_child;
  } keymgr_dpe_policy_t;

  localparam keymgr_dpe_policy_t DEFAULT_UDS_POLICY = '{
    allow_keygen  : 1'b0,
    retain_parent : 1'b0,
    exportable    : 1'b0,
    allow_child   : 1'b1
  };

  localparam logic [KeyVersionWidth-1:0] DEFAULT_UDS_MAX_KEY_VERSION = '0;


  /////////////////////
  // Keymgr_dpe: FSM //
  /////////////////////

  // Encoding generated with:
  // $ ./util/design/sparse-fsm-encode.py -d 5 -m 9 -n 10 \
  //      -s 3359281180 --language=sv
  //
  // Hamming distance histogram:
  //
  //  0: --
  //  1: --
  //  2: --
  //  3: --
  //  4: --
  //  5: |||||||||||||||||||| (52.78%)
  //  6: ||||||||||||||| (41.67%)
  //  7: | (2.78%)
  //  8: | (2.78%)
  //  9: --
  // 10: --
  //
  // Minimum Hamming distance: 5
  // Maximum Hamming distance: 8
  // Minimum Hamming weight: 3
  // Maximum Hamming weight: 8
  //
  localparam int StateWidth = 10;
  typedef enum logic [StateWidth-1:0] {
    StCtrlDpeReset         = 10'b1000011111,
    StCtrlDpeEntropyReseed = 10'b1111000011,
    StCtrlDpeRandom        = 10'b0001110010,
    StCtrlDpeRootKey       = 10'b0110101010,
    StCtrlDpeAvailable     = 10'b0111111101,
    StCtrlDpeWipe          = 10'b0001000101,
    StCtrlDpeDisabling     = 10'b1010110001,
    StCtrlDpeDisabled      = 10'b1100100100,
    StCtrlDpeInvalid       = 10'b1101011000
  } keymgr_dpe_working_state_e;

  // Enumeration for working state exposed to software
  typedef enum logic [1:0] {
    StWorkDpeReset = 0,
    StWorkDpeAvailable,
    StWorkDpeDisabled,
    StWorkDpeInvalid
  } keymgr_dpe_exposed_working_state_e;


  /////////////////////////////////////////////
  // Keymgr_dpe: Default Lfsr configurations //
  /////////////////////////////////////////////

  // These LFSR parameters have been generated with
  // $ util/design/gen-lfsr-seed.py --width 64 --seed 691876113 --prefix ""
  parameter int LfsrWidth = 64;
  typedef logic [LfsrWidth-1:0] lfsr_seed_t;
  typedef logic [LfsrWidth-1:0][$clog2(LfsrWidth)-1:0] lfsr_perm_t;
  parameter lfsr_seed_t RndCnstLfsrSeedDefault = 64'h22d326255bd24320;
  parameter lfsr_perm_t RndCnstLfsrPermDefault = {
    128'h16108c9f9008aa37e5118d1ec1df64a7,
    256'h24f3f1b73537f42d38383ee8f897286df81d49ab54b6bbbb666cbd1a16c41252
  };

  // Random permutation
  // This permutation has been generated with:
  // $ util/design/gen-lfsr-seed.py --width 32 --seed 691876115 --prefix ""
  parameter int RandWidth = LfsrWidth / 2;
  typedef logic [RandWidth-1:0][$clog2(RandWidth)-1:0] rand_perm_t;
  parameter rand_perm_t RndCnstRandPermDefault = {
    160'he0c3e74c_df2e1aad_a60b15c9_58e5007d_247b699d
  };


  ///////////////////////////////
  // Keymgr_dpe: Default Seeds //
  ///////////////////////////////

  // These have been generated with the following command by incrementing the --seed argument
  // for every seed.
  // util/design/gen-lfsr-seed.py --width 256 --seed 7535190 --prefix ""
  typedef logic [SeedWidth-1:0] seed_t;
  // seed argument: --seed 7535190
  parameter seed_t RndCnstRevisionSeedDefault =
    256'h69802e51_bacf8874_e650d692_e3d8a646_2d3f158f_0bf7961d_d346f880_b4d52170;
  // seed argument: --seed 7535194
  parameter seed_t RndCnstSoftOutputSeedDefault =
    256'h23cbe85e_62e39992_4ab8d6a6_acbf12f0_0ca6f488_63eaa428_ffb11b26_c5282b14;
  // seed argument: --seed 7535195
  parameter seed_t RndCnstHardOutputSeedDefault =
    256'h0877ef0b_9aceaefc_5693b1aa_7e43a7f3_dee7d63b_64e73e18_2b49cbf8_72872f2c;

  // Target based deriviation seeds
  // These are used during the generation stages for sideload
  // seed argument: --seed 7535196
  parameter seed_t RndCnstNoneSeedDefault =
    256'h6013ba4d_8d04fe4f_80cb0472_536c9679_08b82f1d_98a4e405_cb4680ec_3a4a8d7a;
  // seed argument: --seed 7535197
  parameter seed_t RndCnstAesSeedDefault =
    256'he16a8fa9_5b613cd5_fb9ad23f_bd8347e1_64e45dac_5d08a41b_e83caa37_e03d9482;
  // seed argument: --seed 7535198
  parameter seed_t RndCnstKmacSeedDefault =
    256'hc57f4c0b_b308e83f_3fc4bc63_d87dd67d_9071dc1c_e19484c8_3c94fb97_dd634369;
  // seed argument: --seed 7535199
  parameter seed_t RndCnstOtbnSeedDefault =
    256'hcbcb4d2d_0abeb81b_ca7451ae_d1e2479d_ba13530a_d046b945_646aa127_bd4f6a38;
  // seed argument: --seed 7535201
  parameter seed_t RndCnstHmacSeedDefault =
    256'h64812715_c6be53f9_e159a531_3e2e534c_af6357aa_68dbd6a0_852693ca_490f6810;
  // seed argument: --seed 7535202
  parameter seed_t RndCnstFieldEntropySeedDefault =
    256'h19669f9d_6d107781_779533fd_58546820_b8339f55_694f5a36_ee23e819_00f8fc6b;

  //////////////////////////////////
  // Keymgr_dpe: Internal Secrets //
  //////////////////////////////////

  // Internal key struct
  typedef struct packed {
    logic valid;
    logic [Shares-1:0][InternalKeyWidth-1:0] key;
  } internal_key_t;


  /////////////////////////////
  // Keymgr_dpe: Seed Inputs //
  /////////////////////////////

  // Input struct for secrets required by the keymgr dpe.
  typedef struct packed {
    logic [InternalKeyWidth-1:0] share0;
    logic                        share0_valid;
    logic [InternalKeyWidth-1:0] share1;
    logic                        share1_valid;
  } keymgr_dpe_creator_root_key_t;

  typedef struct packed {
    logic [SeedWidth-1:0] secret;
    logic                 secret_valid;
  } keymgr_dpe_field_entropy_t;

  typedef struct packed {
    logic [SeedWidth-1:0] seed;
    logic                 seed_valid;
  } keymgr_dpe_creator_seed_t;

  typedef struct packed {
    logic [SeedWidth-1:0] seed;
    logic                 seed_valid;
  } keymgr_dpe_owner_seed_t;

  // Split due to linter limitation
  parameter keymgr_dpe_creator_root_key_t KEYMGR_DPE_CREATOR_ROOT_KEY_DEFAULT = '{
    share0       : {
      192'h63285532c486da16c9f1331285040771502fc6acf34bc6a1,
      192'h7ab36a50bdb230e94c461620e8d4097ee7caeac893cabaed
    },
    share0_valid : 1'b1,
    share1       : {
      192'hf1cff3d4e029b6138242e1bae0b706e55bd6e5f1951fa6ce,
      192'h0b925a8453a4e8685a5757fd9f7e6ee2195e629f3d349ce9
    },
    share1_valid : 1'b1
  };

  // Split due to linter limitation
  parameter keymgr_dpe_creator_root_key_t KEYMGR_DPE_SECONDARY_ROOT_KEY_DEFAULT = '{
    share0       : {
      192'h45fc42b413291167f4e21848cdd1616079d6b79ec9abd881,
      192'h39e935084268b9afa1d9e08035ab2e1187cf0365e84e4aa4
    },
    share0_valid : 1'b0,
    share1       : {
      192'hc235623f320ee6474698c1223f39128ba79bd6b9a8220a19,
      192'he07d7dce2462cda2ff73c5a6ff10da115158467909389c4a
    },
    share1_valid : 1'b0
  };

  parameter keymgr_dpe_field_entropy_t KEYMGR_DPE_FIELD_ENTROPY_DEFAULT = '{
    secret       : 256'h3b7828287b9f2de22908788d726f352f5b116ea077166140f5581458f7ac74b7,
    secret_valid : 1'b0
  };

  parameter keymgr_dpe_creator_seed_t KEYMGR_DPE_CREATOR_SEED_DEFAULT = '{
    seed         : 256'hc7c50b38655cc87f821e5b07fed85d2c07e222a9e00bef308b3eccba0ba406fa,
    seed_valid   : 1'b1
  };

  parameter keymgr_dpe_owner_seed_t KEYMGR_DPE_OWNER_SEED_DEFAULT = '{
    seed         : 256'hf5052c0f14782d8b066be9f49c0b2000d3643ff3723ea7db972f69cd3e2e3e68,
    seed_valid   : 1'b1
  };


  /////////////////////////////////
  // Keymgr_dpe: Key Connections //
  /////////////////////////////////

  // Key connection to modules consuming narrow hw keys
  typedef struct packed {
    logic valid;
    logic [Shares-1:0][HwKeyWidth-1:0] key;
  } hw_key_req_t;

  // Key connection to modules consuming wide hw keys
  typedef struct packed {
    logic valid;
    logic [Shares-1:0][WideHwKeyWidth-1:0] key;
  } wide_hw_key_req_t;

  parameter hw_key_req_t HW_KEY_REQ_DEFAULT = '{
    valid : 1'b0,
    key   : {Shares{HwKeyWidth'(32'hDEADBEEF)}}
  };

  parameter wide_hw_key_req_t WIDE_HW_KEY_REQ_DEFAULT = '{
    valid : 1'b0,
    key   : {Shares{WideHwKeyWidth'(32'hDEADBEEF)}}
  };


  ////////////////////////////////////
  // Keymgr_dpe: Verify KMAC digest //
  ////////////////////////////////////

  parameter int MinSharedDigestWidth = 256;
  typedef logic [MinSharedDigestWidth-1:0][$clog2(MinSharedDigestWidth)-1:0] key_perm_t;
  // This permutation has been generated with:
  // $ util/design/gen-lfsr-seed.py --width 256 --seed 691876112 --prefix ""
  parameter key_perm_t RndCnstKeyPermDefault = {
    256'h555148c6_a00eb619_c2c31308_53ebcd9d_16105b3e_7e72bbcb_bdc84931_dc18ad4f,
    256'hafd08a30_819299bc_d6d97c39_9f440f14_a1a6fc0d_46e63b9c_0596652b_c9db2523,
    256'h54986c4c_7b439403_bea92132_fde70a87_d468e1b0_454a415e_820c50f8_ec77e375,
    256'he4859a80_57eec1b4_2a6688bf_369bccf9_a2a4e86a_e9b8d3d8_1a048e5a_7960cf62,
    256'h7d344d2c_d13dae61_df581233_5d207ada_4e0bd242_de5f59f1_c51c2e74_1b9517ca,
    256'hb7e0eadd_02e5892f_386df573_3a476f52_b58c63b9_3c4b1d91_ab672983_f426aa64,
    256'h90ba1527_012d24fb_9e861f40_93a8a706_ed3fac11_78f65cf2_a36bc7b3_b269c4c0,
    256'h071e0997_288ba5d7_846ef0ff_b17f22d5_ce71fef7_70008f35_f376fa56_37e2ef8d
  };

  // Key shares truncated to the width shared by all keys derived from the KMAC digest
  typedef struct packed {
    logic [Shares-1:0][MinSharedDigestWidth-1:0] key;
  } min_shared_digest_t;


  ///////////////////////////////////////
  // Keymgr_dpe: Boot Stage & Key Slot //
  ///////////////////////////////////////

  // Enumeration for boot stage. In the BootStageRuntime stage, there is no limit on the number of
  // advance calls.
  parameter int DpeBootStagesWidth = 3;
  typedef enum logic [DpeBootStagesWidth-1:0] {
    BootStageCreator    = 0,
    BootStageCreatorInt = 1,
    BootStageOwnerInt   = 2,
    BootStageOwner      = 3,
    BootStageRuntime    = 4
  } keymgr_dpe_boot_stage_e;

  // An internal secret key slot
  typedef struct packed {
    logic valid;
    keymgr_dpe_boot_stage_e boot_stage;
    logic [Shares-1:0][InternalKeyWidth-1:0] key;
    logic [KeyVersionWidth-1:0] max_key_version;
    keymgr_dpe_policy_t key_policy;
  } keymgr_dpe_slot_t;

  // Internal metadata for each slot
  typedef struct packed {
    keymgr_dpe_policy_t key_policy;
    keymgr_dpe_boot_stage_e boot_stage;
    logic valid;
    logic [KeyVersionWidth-1:0] max_key_version;
  } keymgr_dpe_metadata_slot_t;

  typedef enum logic [2:0] {
    SlotUpdateIdle,
    SlotRandomizeAll,
    SlotLoadRoot,
    SlotLoadSecondaryRoot,
    SlotLoadFromKmac,
    SlotErase,
    SlotWipeInternalOnly,
    SlotWipeAll
  } keymgr_dpe_key_update_e;


  /////////////////////////////////////////
  // Keymgr_dpe: Life Cycle Enable Usage //
  /////////////////////////////////////////

  // Keymgr_dpe requires more lc_en copies than keymgr
  typedef enum logic [2:0] {
    KeymgrDpeEnCtrl,
    KeymgrDpeEnCfg,
    KeymgrDpeEnBinding,
    KeymgrDpeEnDebug,
    KeymgrDpeEnLast
  } keymgr_dpe_lc_en_usage_e;


  //////////////////////////
  // Keymgr_dpe: Sideload //
  //////////////////////////

  // Enumeration for sideload sel
  typedef enum logic [2:0] {
    None,
    Aes,
    Kmac,
    Otbn,
    Hmac
  } keymgr_dpe_key_dest_e;

  // Enumeration for actual key slot idx
  typedef enum logic [2:0] {
    AesIdx,
    KmacIdx,
    OtbnIdx,
    HmacIdx,
    LastIdx
  } keymgr_dpe_sideload_slot_idx_e;

  typedef enum logic [2:0] {
    SideLoadClrIdle,
    SideLoadClrAes,
    SideLoadClrKmac,
    SideLoadClrOtbn,
    SideLoadClrHmac
  } keymgr_dpe_sideload_clr_e;


  /////////////////////////////////
  // Keymgr_dpe: Errors & Faults //
  /////////////////////////////////

  // keymgr_dpe has 4 categories of errors
  // sync errors  - recoverable errors that happen during keymgr_dpe operation
  // async errors - recoverable errors that happen asynchronously
  // sync faults  - fatal errors that happen during keymgr_dpe operation
  // async faults - fatal errors that happen asynchronously

  typedef enum logic [1:0] {
    SyncErrInvalidOp,
    SyncErrInvalidIn,
    SyncErrLastIdx
  } keymgr_dpe_sync_error_e;

  typedef enum logic [1:0] {
    AsyncErrShadowUpdate,
    AsyncErrLastIdx
  } keymgr_dpe_async_error_e;

  typedef enum logic [1:0] {
    SyncFaultKmacOp,
    SyncFaultKmacOut,
    SyncFaultSideSel,
    SyncFaultLastIdx
  } keymgr_dpe_sync_fault_e;

  typedef enum logic [3:0] {
    AsyncFaultKmacCmd,
    AsyncFaultKmacFsm,
    AsyncFaultKmacDone,
    AsyncFaultRegIntg,
    AsyncFaultShadow,
    AsyncFaultFsmIntg,
    AsyncFaultFsmChk,
    AsyncFaultCntErr,
    AsyncFaultRCntErr,
    AsyncFaultSideErr,
    AsyncFaultSlotEcc,
    AsyncFaultSlotUpdate,
    AsyncFaultLastIdx
  } keymgr_dpe_async_fault_e;

  // Bit position of fault status
  typedef enum logic [3:0] {
    FaultKmacCmd,
    FaultKmacFsm,
    FaultKmacDone,
    FaultKmacOp,
    FaultKmacOut,
    FaultRegIntg,
    FaultShadow,
    FaultCtrlFsm,
    FaultCtrlFsmChk,
    FaultCtrlCnt,
    FaultReseedCnt,
    FaultSideFsm,
    FaultSideSel,
    FaultSlotEcc,
    FaultSlotUpdate,
    FaultLastPos
  } keymgr_dpe_fault_pos_e;

  // Bit position of error code
  // Error is encoded as 1 error per bit
  typedef enum logic [2:0] {
    ErrInvalidOp,
    ErrInvalidIn,
    ErrShadowUpdate,
    ErrLastPos
  } keymgr_dpe_err_pos_e;


  ///////////////////////////
  // Keymgr_dpe: Functions //
  ///////////////////////////

  // perm_data
  function automatic logic[RandWidth-1:0] perm_data (logic [RandWidth-1:0] data,
    rand_perm_t perm_sel);
    logic [RandWidth-1:0] perm;

    for (int k = 0; k < RandWidth; k++) begin : gen_data_loop
      perm[k] = data[perm_sel[k]];
    end
    return perm;
  endfunction

  // Truncate each share of an internal key to the lower `MinSharedDigestWidth` bits
  function automatic min_shared_digest_t trunc_internal_key(
      logic [Shares-1:0][InternalKeyWidth-1:0] key);
    min_shared_digest_t digest;
    logic [Shares-1:0][(InternalKeyWidth-MinSharedDigestWidth)-1:0] unused_key;

    for (int s = 0; s < Shares; s++) begin : gen_share_loop
      digest.key[s] = key[s][MinSharedDigestWidth-1:0];
      unused_key[s] = key[s][InternalKeyWidth-1:MinSharedDigestWidth];
    end
    return digest;
  endfunction

  // Permute all shares with the same permutation
  function automatic min_shared_digest_t perm_shared_digest(min_shared_digest_t data,
                                                           key_perm_t perm_sel);
    min_shared_digest_t perm;

    for (int s = 0; s < Shares; s++) begin : gen_share_loop
      for (int k = 0; k < MinSharedDigestWidth; k++) begin : gen_perm_loop
        perm.key[s][k] = data.key[s][perm_sel[k]];
      end
    end
    return perm;
  endfunction

  // checks for all 0's or all 1's of value
  function automatic logic valid_key_chk (logic [InternalKeyWidth-1:0] value);
    return |value & ~&value;
  endfunction

  // extract all metadata from a slot
  function automatic keymgr_dpe_metadata_slot_t extract_metadata_from_slot (keymgr_dpe_slot_t slot);
    // read unused signal to avoid linter warnings
    logic [Shares-1:0][InternalKeyWidth-1:0] unused_key = slot.key;
    return keymgr_dpe_metadata_slot_t'{
      slot.key_policy,
      slot.boot_stage,
      slot.valid,
      slot.max_key_version
    };
  endfunction

endpackage : keymgr_dpe_pkg
