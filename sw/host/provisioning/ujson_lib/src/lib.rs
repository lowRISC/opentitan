// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

use indexmap::IndexMap;

pub mod provisioning_data;

/// Max sizes of the UJSON structs below when they are serialized.
///
/// They are obtained by running the following FPGA test:
/// bazel test --test_output=streamed \
///  //sw/device/silicon_creator/manuf/tests:ujson_msg_size_functest
///
/// A host test also checks the size of the certgen inputs:
/// //sw/host/provisioning/ujson_lib:ujson_lib_test
///
/// These should match the constants in:
/// sw/device/lib/testing/json/provisioning_data.h
pub const SERDES_SHA256_HASH_SERIALIZED_MAX_SIZE: usize = 98;
pub const LC_TOKEN_HASH_SERIALIZED_MAX_SIZE: usize = 52;
pub const MANUF_CERTGEN_INPUTS_SERIALIZED_MAX_SIZE: usize = 227;
pub const PERSO_BLOB_SERIALIZED_MAX_SIZE: usize = 20535;

pub struct UjsonPayloads {
    /// HashMap of "Name" --> "UJSON data" sent from the Host to the Device
    /// during provisioning.
    pub dut_in: IndexMap<String, String>,
}

#[cfg(test)]
mod tests {
    use super::*;
    use arrayvec::ArrayVec;
    use provisioning_data::ManufCertgenInputs;

    #[test]
    fn longest_certgen_inputs() -> serde_json::Result<()> {
        let certgen_inputs = ManufCertgenInputs {
            dice_auth_key_key_id: ArrayVec::from([u8::MAX; 20]),
            ext_auth_key_key_id: ArrayVec::from([u8::MAX; 20]),
            // All blob versions have a single digit.
            blob_version: 1,
        };
        assert_eq!(
            serde_json::to_string(&certgen_inputs)?.len(),
            MANUF_CERTGEN_INPUTS_SERIALIZED_MAX_SIZE
        );
        Ok(())
    }
}
