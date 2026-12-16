// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

use serde::{Deserialize, Deserializer, Serialize, Serializer};
use sha2::Digest;
use std::fmt;
use std::str::FromStr;

use crate::crypto::Error;

#[derive(Clone, Copy, PartialEq, Eq)]
pub struct Sha384Digest {
    pub digest: [u8; 48],
}

impl Default for Sha384Digest {
    fn default() -> Self {
        Self { digest: [0u8; 48] }
    }
}

impl Sha384Digest {
    pub fn hash(data: impl AsRef<[u8]>) -> Self {
        let mut hasher = sha2::Sha384::new();
        hasher.update(data);
        Self {
            digest: hasher.finalize().into(),
        }
    }

    pub fn to_vec(&self) -> Vec<u8> {
        self.digest.to_vec()
    }
}

impl Serialize for Sha384Digest {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        serializer.serialize_bytes(&self.digest)
    }
}

impl<'de> Deserialize<'de> for Sha384Digest {
    fn deserialize<D: Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        let bytes = serde_bytes::ByteBuf::deserialize(deserializer)?;
        Self::try_from(bytes.as_slice()).map_err(serde::de::Error::custom)
    }
}

impl AsRef<[u8]> for Sha384Digest {
    fn as_ref(&self) -> &[u8] {
        &self.digest
    }
}

impl TryFrom<&[u8]> for Sha384Digest {
    type Error = Error;
    fn try_from(data: &[u8]) -> std::result::Result<Self, Self::Error> {
        Ok(Sha384Digest {
            digest: data
                .try_into()
                .map_err(|_| Error::InvalidHash(hex::encode(data)))?,
        })
    }
}

impl FromStr for Sha384Digest {
    type Err = anyhow::Error;
    fn from_str(s: &str) -> std::result::Result<Self, Self::Err> {
        let s = s.trim_start_matches("0x");
        let data = hex::decode(s)?;
        Ok(Sha384Digest {
            digest: data.try_into().map_err(|_| Error::InvalidHash(s.into()))?,
        })
    }
}

impl fmt::Display for Sha384Digest {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}", hex::encode(self))
    }
}

impl fmt::Debug for Sha384Digest {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Sha384Digest")
            .field("digest", &self.to_string())
            .finish()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_sha384() {
        fn check(msg: &str, digest: &str) {
            assert_eq!(Sha384Digest::hash(msg).to_string(), digest);
        }
        // Standard NIST FIPS 180-4 SHA-384 test vectors.
        check(
            "",
            "38b060a751ac96384cd9327eb1b1e36a21fdb71114be07434c0cc7bf63f6e1da274edebfe76f65fbd51ad2f14898b95b",
        );
        check(
            "abc",
            "cb00753f45a35e8bb5a03d699ac65007272c32ab0eded1631a8b605a43ff5bed8086072ba1e7cc2358baeca134c825a7",
        );
    }
}
