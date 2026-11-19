// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

use std::borrow::Cow;
use std::collections::HashSet;
use std::convert::TryInto;
use std::fs::File;
use std::io::{Read, Write};
use std::mem::{align_of, offset_of, size_of};
use std::path::{Path, PathBuf};

use anyhow::{Context, Result, bail, ensure};
use ml_dsa::{MlDsa87, VerifyingKey};
use sphincsplus::{SphincsPlus, SpxDomain, SpxPublicKey, SpxSecretKey};
use thiserror::Error;
use zerocopy::{FromBytes, IntoBytes};

use crate::crypto::ecdsa::{EcdsaPrivateKey, EcdsaPublicKey, EcdsaRawPublicKey, EcdsaRawSignature};
use crate::crypto::mldsa::mldsa_verify;
use crate::crypto::sha256::Sha256Digest;
use crate::image::manifest::{
    CHIP_MANIFEST_SIZE, CHIP_MANIFEST_VERSION_MAJOR2, CHIP_ROM_EXT_IDENTIFIER,
    CHIP_ROM_EXT_SIZE_MAX, DELEGATION_REQUIRED_SELECTOR_BITS_HARDWARE_MASK,
    DELEGATION_USAGE_CONSTRAINT_HARDWARE_MASK, MANIFEST_EXT_ID_DELEGATION_CERT,
    MANIFEST_EXT_ID_DELEGATION_CERT_MLDSA, MANIFEST_EXT_ID_DELEGATION_CERT_SPX,
    MANIFEST_EXT_ID_MLDSA87_KEY, MANIFEST_EXT_ID_MLDSA87_SIGNATURE, MANIFEST_EXT_ID_SPX_KEY,
    MANIFEST_EXT_ID_SPX_SIGNATURE, MANIFEST_EXT_NAME_SPX_SIGNATURE,
    MANIFEST_EXT_TABLE_ENTRY_DELEGATION_CHAIN, MANIFEST_EXT_TABLE_ENTRY_DELEGATION_CHAIN_PQ,
    MLDSA87_IMAGE_CONTEXT, MLDSA87_PUBLIC_KEY_BYTES, MLDSA87_SIGNATURE_BYTES, Manifest,
    ManifestExtDelegationChain, ManifestExtDelegationChainSpx, ManifestExtHeader, ManifestKind,
    SigverifyEcdsaP256PublicKey, SigverifyEcdsaP256Signature, SigverifySpxSignature,
};
use crate::image::manifest_def::{ManifestSigverifyBuffer, ManifestSpec, le_bytes_to_word_arr};
use crate::image::manifest_ext::{
    ManifestExtEntry, ManifestExtEntrySpec, delegation_cert_alg_spx_domain,
    delegation_cert_preimage, is_ecdsa_signature_zero, is_spx_signature_zero,
    validate_delegation_chain, validate_manifest_selector_bits,
};
use crate::util::file::{FromReader, ToWriter};
use crate::util::parse_int::ParseInt;

#[derive(Debug, Error)]
pub enum ImageError {
    #[error("Incomplete read: expected to read {0} bytes but read {1} bytes")]
    IncompleteRead(usize, usize),
    #[error("Failed to parse image manifest.")]
    Parse,
    #[error("Extension data overflows flash image.")]
    ExtensionOverflow,
    #[error("Extension table index is out of bounds.")]
    BadExtensionTableIndex,
    #[error("Extension ID 0x{0:x} not in manifest table.")]
    NoExtensionTableEntry(u32),
    #[error("Extension 0x{0:x} is not aligned to word boundary.")]
    BadExtensionAlignment(u32),
    #[error("Invalid placement of signed extension 0x{0:x}.")]
    MisplacedSignedExtension(u32),
    #[error("Invalid manifest major version: {0}. ECDSA support requires major version {1}.")]
    InvalidManifestVersionforEcdsa(u16, u16),
    #[error("Invalid signed region end 0x{0:x}.")]
    BadSignedRegionEnd(u32),
}

pub enum MainSignatureParams {
    Ecdsa(EcdsaRawPublicKey, EcdsaRawSignature),
}

pub struct SpxSignatureParams {
    key: SpxPublicKey,
    signature: [u8; 7856],
}

/// The ML-DSA-87 key and signature extensions.
pub struct Mldsa87SignatureParams {
    key: VerifyingKey<MlDsa87>,
    signature: [u8; MLDSA87_SIGNATURE_BYTES],
}

/// The manifest always holds an ECDSA-P256 public key and signature whereas the
/// SPX+ and ML-DSA-87 keys and signatures are optional manifest extensions.
pub struct SigverifyParams {
    pub main_sig_params: MainSignatureParams,
    pub spx_sig_params: Option<SpxSignatureParams>,
    pub mldsa87_sig_params: Option<Mldsa87SignatureParams>,
    pub spx_hash_reversal_bug: bool,
}

impl SigverifyParams {
    pub fn new(
        main_sig_params: MainSignatureParams,
        spx_sig_params: Option<SpxSignatureParams>,
        mldsa87_sig_params: Option<Mldsa87SignatureParams>,
    ) -> Self {
        SigverifyParams {
            main_sig_params,
            spx_sig_params,
            mldsa87_sig_params,
            spx_hash_reversal_bug: false,
        }
    }
    pub fn with_hash_reversal_bug(mut self, bug: bool) -> Self {
        self.spx_hash_reversal_bug = bug;
        self
    }

    // Verify the main image signature.
    pub fn verify(&self, digest: &Sha256Digest) -> Result<()> {
        match &self.main_sig_params {
            MainSignatureParams::Ecdsa(key, sig) => {
                let ecdsa_key: EcdsaPublicKey = key.try_into()?;
                ecdsa_key.verify(digest, sig)?;
            }
        }
        Ok(())
    }

    // Verify the optional SPX+ signature.
    pub fn spx_verify(&self, b: &[u8], domain: SpxDomain) -> Result<()> {
        if let Some(spx) = &self.spx_sig_params {
            let msg = match domain {
                SpxDomain::PreHashedSha256 => Cow::from(if self.spx_hash_reversal_bug {
                    Sha256Digest::hash(b).to_vec_rev()
                } else {
                    Sha256Digest::hash(b).to_vec()
                }),
                _ => Cow::from(b),
            };
            spx.key.verify(domain, &spx.signature, &msg)?;
        } else {
            bail!("No SPX signature found");
        }

        Ok(())
    }

    // Verify the optional ML-DSA-87 signature (pure mode).
    pub fn mldsa87_verify(&self, b: &[u8]) -> Result<()> {
        let mldsa = self
            .mldsa87_sig_params
            .as_ref()
            .context("No ML-DSA-87 signature found")?;
        mldsa_verify(&mldsa.key, MLDSA87_IMAGE_CONTEXT, &mldsa.signature, b)
    }
}

/// A buffer with the same alignment as `Manifest` for storing image data.
#[repr(C)]
#[derive(Debug)]
pub struct ImageData {
    pub bytes: [u8; Image::MAX_SIZE],
    _align: [Manifest; 0],
}

impl Default for ImageData {
    fn default() -> Self {
        ImageData {
            bytes: [0xFF; Image::MAX_SIZE],
            _align: [],
        }
    }
}

#[derive(Debug, Default)]
pub struct Image {
    // TODO(cfrantz): We should use Box::new_uninit to create this, as the
    // scheme of allowing Box::default to initialize this creates a copy on
    // the stack and then copies it into the Box.  Unfortunately, Box::new_uninit
    // is nightly-only (rust-lang#63291).
    //
    // For now, I've increased the thread stack size for opentitanlib_test to
    // avoid the test overflowing its stack while initializing this item.
    data: Box<ImageData>,
    pub size: usize,
}

#[derive(Debug)]
pub struct SubImage<'a> {
    pub kind: ManifestKind,
    pub offset: usize,
    pub manifest: &'a Manifest,
    pub data: &'a [u8],
}

#[derive(Debug)]
pub enum ImageChunk {
    Concat(PathBuf),
    Offset(PathBuf, usize),
}

#[derive(Debug, Default)]
pub struct ImageAssembler {
    pub size: usize,
    pub mirrored: bool,
    pub chunks: Vec<ImageChunk>,
}

impl FromReader for Image {
    /// Reads in an `Image`.
    fn from_reader(mut r: impl Read) -> Result<Self> {
        let mut image = Image::default();
        image.size = r.read(&mut image.data.bytes)?;
        Ok(image)
    }
}

impl ToWriter for Image {
    /// Writes out the `Image`.
    fn to_writer(&self, w: &mut impl Write) -> Result<()> {
        w.write_all(&self.data.bytes[..self.size])?;
        Ok(())
    }
}

impl Image {
    pub const MAX_SIZE: usize = 1024 * 1024;

    /// Constructs an `Image` from an in-memory byte slice.
    pub fn from_buffer(buf: &[u8]) -> Result<Self> {
        ensure!(
            buf.len() <= Image::MAX_SIZE,
            ImageError::IncompleteRead(buf.len(), Image::MAX_SIZE)
        );
        let mut image = Image::default();
        image.data.bytes[..buf.len()].copy_from_slice(buf);
        image.size = buf.len();
        Ok(image)
    }

    /// Perform a sanity check to ensure that the image comes with manifest.
    ///
    /// Note that passing the sanity check doesn't guarantee that the manifest is valid.
    pub fn manifest_sanity_check(&self) -> Result<()> {
        let manifest = self.borrow_manifest()?;
        let len = self.data.bytes.len() as u32;

        ensure!(manifest.signed_region_end <= len);
        ensure!(manifest.length <= len);
        ensure!(manifest.code_start < len);
        ensure!(manifest.code_end < len);
        ensure!(manifest.entry_point < len);
        ensure!(manifest.extensions.entries.iter().all(|x| x.offset < len));

        // We allow the ROM_EXT to be larger than maximum slot size to support provisioning flows
        // and future ROM_EXT expansion if needed.
        if (manifest.identifier == CHIP_ROM_EXT_IDENTIFIER)
            && (manifest.length > CHIP_ROM_EXT_SIZE_MAX)
        {
            log::warn!("ROM_EXT is larger than 64k. Link offsets may need recalculating.");
        }

        Ok(())
    }

    // Retrieve the SPX+ signature from the image, if present.
    fn get_spx_signature(&self) -> Result<Option<SpxSignatureParams>> {
        let ext_tab = self.borrow_manifest()?.extensions.entries;
        let key_o = ext_tab
            .iter()
            .find(|e| e.identifier == MANIFEST_EXT_ID_SPX_KEY);
        let sig_o = ext_tab
            .iter()
            .find(|e| e.identifier == MANIFEST_EXT_ID_SPX_SIGNATURE);

        match (key_o, sig_o) {
            (Some(key_e), Some(sig_e)) => {
                const KEY_SIZE: usize = 32; // SPX+ public key size.
                const SIG_SIZE: usize = std::mem::size_of::<SigverifySpxSignature>();

                let mut key_bytes = [0u8; KEY_SIZE];
                let mut signature = [0u8; SIG_SIZE];
                let k_ofs = (key_e.offset + 8) as usize;
                let s_ofs = (sig_e.offset + 8) as usize;

                key_bytes.copy_from_slice(&self.data.bytes[k_ofs..k_ofs + KEY_SIZE]);
                signature.copy_from_slice(&self.data.bytes[s_ofs..s_ofs + SIG_SIZE]);

                let key = SpxPublicKey::from_bytes(SphincsPlus::Sha2128sSimple, &key_bytes)?;

                Ok(Some(SpxSignatureParams { key, signature }))
            }
            (_, _) => Ok(None),
        }
    }

    // Retrieve the ML-DSA-87 signature from the image, if present.
    fn get_mldsa87_signature(&self) -> Result<Option<Mldsa87SignatureParams>> {
        let ext_tab = self.borrow_manifest()?.extensions.entries;
        let ext_data = |id: u32, len: usize| {
            ext_tab
                .iter()
                .find(|e| e.identifier == id)
                .map(|e| {
                    let ofs = e.offset as usize + size_of::<ManifestExtHeader>();
                    self.data
                        .bytes
                        .get(ofs..ofs + len)
                        .ok_or(ImageError::ExtensionOverflow)
                })
                .transpose()
        };

        match (
            ext_data(MANIFEST_EXT_ID_MLDSA87_KEY, MLDSA87_PUBLIC_KEY_BYTES)?,
            ext_data(MANIFEST_EXT_ID_MLDSA87_SIGNATURE, MLDSA87_SIGNATURE_BYTES)?,
        ) {
            (Some(key), Some(signature)) => Ok(Some(Mldsa87SignatureParams {
                key: VerifyingKey::decode(&key.try_into()?),
                signature: signature.try_into()?,
            })),
            (_, _) => Ok(None),
        }
    }

    pub fn get_sigverify_params_from_manifest(&self) -> Result<SigverifyParams> {
        let manifest = self.borrow_manifest()?;
        let manifest_def: ManifestSpec = manifest.try_into()?;

        let spx_sig_params = self.get_spx_signature()?;
        let mldsa87_sig_params = self.get_mldsa87_signature()?;

        let pub_key = manifest_def
            .pub_key()
            .ok_or(ImageError::Parse)?
            .to_le_bytes();

        let signature = manifest_def
            .signature()
            .ok_or(ImageError::Parse)?
            .to_le_bytes();

        let ecdsa_pub_key = EcdsaRawPublicKey::read(&mut std::io::Cursor::new(pub_key))?;
        let ecdsa_sig = EcdsaRawSignature::read(&mut std::io::Cursor::new(signature))?;

        Ok(SigverifyParams::new(
            MainSignatureParams::Ecdsa(ecdsa_pub_key, ecdsa_sig),
            spx_sig_params,
            mldsa87_sig_params,
        ))
    }

    /// Overwrites all fields in the image's manifest that are defined in `other`.
    pub fn overwrite_manifest(&mut self, other: ManifestSpec) -> Result<()> {
        let manifest = self.borrow_manifest_mut()?;
        let mut manifest_def: ManifestSpec = (&*manifest).try_into()?;
        manifest_def.overwrite_fields(other);
        *manifest = manifest_def.try_into()?;
        Ok(())
    }

    /// Adds an extension to the signed region of this `Image`.
    ///
    /// This will take all the signed extensions in `spec` and append them to the image.
    /// This should be called before adding any unsigned extensions to ensure all extensions that
    /// are a part of the signature exist within the contiguous signed region of the image.
    pub fn add_signed_manifest_extensions(&mut self, spec: &[ManifestExtEntrySpec]) -> Result<()> {
        spec.iter()
            .filter(|entry_spec| entry_spec.is_signed())
            .try_for_each(|entry_spec| {
                self.add_manifest_extension(ManifestExtEntry::from_spec(entry_spec)?)
            })
    }

    /// Adds an extension to the unsigned region of this `Image`.
    ///
    /// This will take all the unsigned extensions in `spec` and append them to the image.
    /// This should only be called once all signed extensions have been added.
    pub fn add_unsigned_manifest_extensions(
        &mut self,
        spec: &[ManifestExtEntrySpec],
    ) -> Result<()> {
        spec.iter()
            .filter(|entry_spec| !entry_spec.is_signed())
            .try_for_each(|entry_spec| {
                self.add_manifest_extension(ManifestExtEntry::from_spec(entry_spec)?)
            })
    }

    /// Adds an extension to the end of this `Image`.
    pub fn add_manifest_extension(&mut self, entry: ManifestExtEntry) -> Result<()> {
        let manifest = self.borrow_manifest()?;

        // A copy of the extension table since we can't borrow as mutable.
        let mut ext_table = manifest.extensions.entries;

        let entry_id = entry.header().identifier;

        // Delegation extensions use fixed Option 2 table slots:
        // - DLGC -> entries[8] (signed = true, appended at tail of signed region)
        // - DLGS -> entries[9] (signed = false, placed after signed_region_end)
        let ext_table_entry = match &entry {
            ManifestExtEntry::DelegationChain(_) => {
                for (idx, e) in ext_table.iter().enumerate() {
                    if idx != MANIFEST_EXT_TABLE_ENTRY_DELEGATION_CHAIN
                        && e.identifier == MANIFEST_EXT_ID_DELEGATION_CERT
                    {
                        bail!(
                            "DLGC extension ID 0x{:08x} must only occupy entries[{}], found in entries[{idx}]",
                            MANIFEST_EXT_ID_DELEGATION_CERT,
                            MANIFEST_EXT_TABLE_ENTRY_DELEGATION_CHAIN
                        );
                    }
                }
                let slot = &mut ext_table[MANIFEST_EXT_TABLE_ENTRY_DELEGATION_CHAIN];
                ensure!(
                    slot.identifier == 0 || slot.identifier == MANIFEST_EXT_ID_DELEGATION_CERT,
                    "Fixed DLGC slot entries[{}] already occupied by 0x{:08x}",
                    MANIFEST_EXT_TABLE_ENTRY_DELEGATION_CHAIN,
                    slot.identifier
                );
                slot.identifier = MANIFEST_EXT_ID_DELEGATION_CERT;
                slot
            }
            ManifestExtEntry::DelegationChainSpx(_) => {
                for (idx, e) in ext_table.iter().enumerate() {
                    if idx != MANIFEST_EXT_TABLE_ENTRY_DELEGATION_CHAIN_PQ
                        && e.identifier == MANIFEST_EXT_ID_DELEGATION_CERT_SPX
                    {
                        bail!(
                            "DLGS extension ID 0x{:08x} must only occupy entries[{}], found in entries[{idx}]",
                            MANIFEST_EXT_ID_DELEGATION_CERT_SPX,
                            MANIFEST_EXT_TABLE_ENTRY_DELEGATION_CHAIN_PQ
                        );
                    }
                }
                let slot = &mut ext_table[MANIFEST_EXT_TABLE_ENTRY_DELEGATION_CHAIN_PQ];
                ensure!(
                    slot.identifier == 0 || slot.identifier == MANIFEST_EXT_ID_DELEGATION_CERT_SPX,
                    "Fixed DLGS slot entries[{}] already occupied by 0x{:08x}",
                    MANIFEST_EXT_TABLE_ENTRY_DELEGATION_CHAIN_PQ,
                    slot.identifier
                );
                slot.identifier = MANIFEST_EXT_ID_DELEGATION_CERT_SPX;
                slot
            }
            _ => ext_table
                .iter_mut()
                .find(|e| e.identifier == entry_id)
                .ok_or(ImageError::NoExtensionTableEntry(entry_id))?,
        };

        // If the extension already exists, overwrite it, else append it to the end of the
        // image.
        let offset = if ext_table_entry.offset != 0 {
            ext_table_entry.offset
        } else {
            let alignment = entry.alignment() as usize;
            let header_size = size_of::<ManifestExtHeader>();
            // Align the offset so that the first data element inside the extension (following the
            // manifest header) starts on a boundary aligned to `alignment` (typically a 2KB page boundary).
            let aligned_size = if alignment > header_size {
                ((self.size + header_size + alignment - 1) & !(alignment - 1)) - header_size
            } else {
                (self.size + alignment - 1) & !(alignment - 1)
            };
            ensure!(
                aligned_size <= Image::MAX_SIZE,
                ImageError::ExtensionOverflow
            );
            self.size = aligned_size;
            ensure!(
                self.size.is_multiple_of(align_of::<u32>()),
                ImageError::BadExtensionAlignment(entry_id)
            );
            self.size.try_into()?
        };
        ext_table_entry.offset = offset;

        // Write the extension to the end of the image.
        let ext_bytes = entry.to_vec();
        let end_index = offset
            .checked_add(ext_bytes.len().try_into()?)
            .ok_or(ImageError::ExtensionOverflow)?;
        let extension_slice = self
            .data
            .bytes
            .get_mut(offset as usize..end_index as usize)
            .ok_or(ImageError::ExtensionOverflow)?;
        extension_slice.copy_from_slice(ext_bytes.as_slice());
        self.size = std::cmp::max(end_index as usize, self.size);

        let manifest = self.borrow_manifest_mut()?;
        manifest.extensions.entries = ext_table;

        Ok(())
    }

    /// Allocates space for a manifest extension and sets the offset in the extension table.
    ///
    /// This function is similar to `add_manifest_extension`, but doesn't populate any data for the
    /// extension. This is necessary to properly set the `length` field of the manifest and the
    /// `offset` field of the manifest extension entry for signing.
    pub fn allocate_manifest_extension(&mut self, id: u32, len: usize) -> Result<()> {
        let aligned_size = (self.size + 3) & !3;
        ensure!(
            aligned_size + len <= Image::MAX_SIZE,
            ImageError::ExtensionOverflow
        );
        self.size = aligned_size;
        let offset = self.size as u32;
        self.borrow_manifest_mut()?
            .extensions
            .entries
            .iter_mut()
            .find(|e| e.identifier == id)
            .ok_or(ImageError::NoExtensionTableEntry(id))?
            .offset = offset;

        self.size = self
            .size
            .checked_add(len)
            .ok_or(ImageError::ExtensionOverflow)?;

        Ok(())
    }

    /// Clears any entry in the manifest extension table that doesn't have an offset.
    ///
    /// This allows a manifest definition with a populated extension table to be used even when
    /// extensions aren't provided.
    pub fn drop_null_extensions(&mut self) -> Result<()> {
        let manifest = self.borrow_manifest_mut()?;

        manifest.extensions.entries.iter_mut().for_each(|e| {
            if e.offset == 0 {
                e.identifier = 0;
            }
        });

        Ok(())
    }

    /// Updates the signature field in the `Manifest` with the provided ECDSA signature.
    pub fn update_ecdsa_signature(&mut self, signature: EcdsaRawSignature) -> Result<()> {
        let manifest = self.borrow_manifest_mut()?;

        // TODO(moidx): Remove check once we have migrated away from RSA keys
        // and start using a key type field in the manifest.
        //
        // Note(cfrantz): I have disabled this error return because we want to test
        // manifests with bad version numbers.  I've replaced the error return with
        // a log message.  As stated by moidx@, we'll remove this once we've
        // completely migrated away from RSA keys.
        // ensure!(
        //     manifest.manifest_version.major == CHIP_MANIFEST_VERSION_MAJOR2,
        //     ImageError::InvalidManifestVersionforEcdsa(
        //         manifest.manifest_version.major,
        //         CHIP_MANIFEST_VERSION_MAJOR2
        //     )
        // );
        if manifest.manifest_version.major != CHIP_MANIFEST_VERSION_MAJOR2 {
            log::error!(
                "Invalid manifest version for ECDSA: {:?}",
                manifest.manifest_version
            );
        }

        let mut manifest_def: ManifestSpec = (&*manifest).try_into()?;

        let signature_bytes = signature
            .r
            .iter()
            .chain(signature.s.iter())
            .copied()
            .collect::<Vec<u8>>();

        manifest_def.update_signature(ManifestSigverifyBuffer::from_le_bytes(signature_bytes)?);
        *manifest = manifest_def.try_into()?;
        Ok(())
    }

    /// Updates the pub_key field in the `Manifest` with the ECDSA public key.
    pub fn update_ecdsa_public_key(&mut self, ecdsa_public_key: EcdsaRawPublicKey) -> Result<()> {
        let manifest = self.borrow_manifest_mut()?;
        let mut manifest_def: ManifestSpec = (&*manifest).try_into()?;

        let key_bytes = ecdsa_public_key
            .x
            .iter()
            .chain(ecdsa_public_key.y.iter())
            .copied()
            .collect::<Vec<u8>>();

        manifest_def.update_pub_key(ManifestSigverifyBuffer::from_le_bytes(key_bytes)?);
        *manifest = manifest_def.try_into()?;
        Ok(())
    }

    pub fn subimages(&self) -> Result<Vec<SubImage<'_>>> {
        let mut result = Vec::new();
        let mut offset = 0;
        while offset < self.size {
            let m = &self.data.bytes[offset..offset + size_of::<Manifest>()];
            let manifest = Manifest::ref_from_bytes(m).map_err(|_| ImageError::Parse)?;
            let kind = ManifestKind(manifest.identifier);
            let mut size = 1;
            if kind.is_known_value() {
                size = manifest.length as usize;
                result.push(SubImage {
                    kind,
                    offset,
                    manifest,
                    data: &self.data.bytes[offset..offset + size],
                });
            }
            // Round up to next 64K offset.
            offset += (size + 65535) & !65535;
        }
        Ok(result)
    }

    pub fn bytes(&self) -> &[u8] {
        &self.data.bytes[..self.size]
    }

    pub fn borrow_manifest(&self) -> Result<&Manifest> {
        let manifest_slice = &self.data.bytes[0..size_of::<Manifest>()];
        let manifest = Manifest::ref_from_bytes(manifest_slice).map_err(|_| ImageError::Parse)?;
        Ok(manifest)
    }

    pub fn borrow_manifest_mut(&mut self) -> Result<&mut Manifest> {
        let manifest_slice = &mut self.data.bytes[0..size_of::<Manifest>()];
        let manifest = Manifest::mut_from_bytes(manifest_slice).map_err(|_| ImageError::Parse)?;
        Ok(manifest)
    }

    /// Updates the length field in the `Manifest`.
    pub fn update_length(&mut self) -> Result<usize> {
        self.borrow_manifest_mut()?.length = self.size as u32;
        Ok(self.size)
    }

    /// Sets the `signed_region_end` field to the end of the last signed extension.
    ///
    /// The end of the signed region is computed as the offset of the first extension that is not
    /// in `signed_ids` or the size of the image if there is no such extension.
    pub fn update_signed_region(&mut self, signed_ids: &HashSet<u32>) -> Result<()> {
        let image_size = self.size as u32;
        let mut first_unsigned_ext = 0u32;
        let manifest = self.borrow_manifest_mut()?;

        let mut ext_table = manifest.extensions.entries;
        ext_table.sort_by(|a, b| a.offset.cmp(&b.offset));
        for e in ext_table {
            // Ignore any extensions that haven't been added to the image.
            if e.offset == 0 {
                continue;
            }
            if signed_ids.contains(&e.identifier) {
                // Since extensions are sorted by offset, if we've already seen an unsigned
                // extension then the signed region is discontinuous.
                ensure!(
                    first_unsigned_ext == 0,
                    ImageError::MisplacedSignedExtension(e.identifier)
                );
            } else if first_unsigned_ext == 0 {
                first_unsigned_ext = e.offset;
            }
        }

        manifest.signed_region_end = if first_unsigned_ext == 0 {
            image_size
        } else {
            first_unsigned_ext
        };

        Ok(())
    }

    /// Operates on the signed region of the image.
    pub fn map_signed_region<F, R>(&self, f: F) -> Result<R>
    where
        F: FnOnce(&[u8]) -> R,
    {
        let end = self.borrow_manifest()?.signed_region_end;
        let region = self
            .data
            .bytes
            .get(offset_of!(Manifest, usage_constraints)..end as usize)
            .ok_or(ImageError::BadSignedRegionEnd(end))?;
        Ok(f(region))
    }

    /// Compute the SHA256 digest for the signed portion of the `Image`.
    pub fn compute_digest(&self) -> Result<Sha256Digest> {
        self.map_signed_region(|v| Sha256Digest::hash(v))
    }

    /// Validates that no delegation extension IDs appear outside their fixed Option 2 slots
    /// (`entries[8]` for `DLGC`, `entries[9]` for `DLGS` / reserved `DLGM`).
    pub fn check_delegation_extension_slots(&self) -> Result<()> {
        let entries = self.borrow_manifest()?.extensions.entries;
        for (idx, e) in entries.iter().enumerate() {
            if e.identifier == 0 && e.offset == 0 {
                continue;
            }
            if idx != MANIFEST_EXT_TABLE_ENTRY_DELEGATION_CHAIN
                && e.identifier == MANIFEST_EXT_ID_DELEGATION_CERT
            {
                bail!(
                    "Misplaced DLGC extension in entries[{idx}] (must be in entries[{}])",
                    MANIFEST_EXT_TABLE_ENTRY_DELEGATION_CHAIN
                );
            }
            if idx != MANIFEST_EXT_TABLE_ENTRY_DELEGATION_CHAIN_PQ
                && (e.identifier == MANIFEST_EXT_ID_DELEGATION_CERT_SPX
                    || e.identifier == MANIFEST_EXT_ID_DELEGATION_CERT_MLDSA)
            {
                bail!(
                    "Misplaced delegation PQ extension 0x{:08x} in entries[{idx}] (must be in entries[{}])",
                    e.identifier,
                    MANIFEST_EXT_TABLE_ENTRY_DELEGATION_CHAIN_PQ
                );
            }
            if ((e.identifier != 0 && e.offset == 0) || (e.identifier == 0 && e.offset != 0))
                && (idx == MANIFEST_EXT_TABLE_ENTRY_DELEGATION_CHAIN
                    || idx == MANIFEST_EXT_TABLE_ENTRY_DELEGATION_CHAIN_PQ)
            {
                bail!(
                    "Half-populated delegation extension table slot entries[{idx}]: id=0x{:08x}, offset=0x{:x}",
                    e.identifier,
                    e.offset
                );
            }
        }
        Ok(())
    }

    /// Returns true if a packed `DLGC` delegation chain is present in `entries[8]`.
    pub fn has_delegation_chain(&self) -> Result<bool> {
        let e =
            self.borrow_manifest()?.extensions.entries[MANIFEST_EXT_TABLE_ENTRY_DELEGATION_CHAIN];
        Ok(e.identifier == MANIFEST_EXT_ID_DELEGATION_CERT && e.offset != 0)
    }

    /// Reads and parses the packed `DLGC` container from fixed slot `entries[8]`, if populated.
    ///
    /// Callers validating a finalized image should also invoke
    /// [`Image::check_delegation_extension_slots`] (which rejects half-populated or misplaced
    /// delegation extension slots).
    pub fn get_delegation_chain(&self) -> Result<Option<(usize, ManifestExtDelegationChain)>> {
        let manifest = self.borrow_manifest()?;
        let entry = manifest.extensions.entries[MANIFEST_EXT_TABLE_ENTRY_DELEGATION_CHAIN];
        if entry.offset == 0 {
            return Ok(None);
        }
        ensure!(
            entry.identifier == MANIFEST_EXT_ID_DELEGATION_CERT,
            "Unexpected identifier 0x{:08x} in DLGC slot entries[{}]",
            entry.identifier,
            MANIFEST_EXT_TABLE_ENTRY_DELEGATION_CHAIN
        );
        let offset = entry.offset as usize;
        ensure!(
            offset >= CHIP_MANIFEST_SIZE as usize && offset.is_multiple_of(4) && offset < self.size,
            ImageError::BadExtensionAlignment(MANIFEST_EXT_ID_DELEGATION_CERT)
        );
        let chain = ManifestExtDelegationChain::from_bytes(&self.data.bytes[offset..self.size])?;
        Ok(Some((offset, chain)))
    }

    /// Reads and parses the packed `DLGS` companion container from fixed slot `entries[9]`, if
    /// populated.
    pub fn get_delegation_chain_spx(
        &self,
    ) -> Result<Option<(usize, ManifestExtDelegationChainSpx)>> {
        let manifest = self.borrow_manifest()?;
        let entry = manifest.extensions.entries[MANIFEST_EXT_TABLE_ENTRY_DELEGATION_CHAIN_PQ];
        if entry.offset == 0 {
            return Ok(None);
        }
        ensure!(
            entry.identifier != MANIFEST_EXT_ID_DELEGATION_CERT_MLDSA,
            "Reserved ML-DSA-87 delegation container (DLGM, 0x{:08x}) is not supported yet",
            MANIFEST_EXT_ID_DELEGATION_CERT_MLDSA
        );
        ensure!(
            entry.identifier == MANIFEST_EXT_ID_DELEGATION_CERT_SPX,
            "Unexpected identifier 0x{:08x} in DLGS slot entries[{}]",
            entry.identifier,
            MANIFEST_EXT_TABLE_ENTRY_DELEGATION_CHAIN_PQ
        );
        let offset = entry.offset as usize;
        ensure!(
            offset >= CHIP_MANIFEST_SIZE as usize && offset.is_multiple_of(4) && offset < self.size,
            ImageError::BadExtensionAlignment(MANIFEST_EXT_ID_DELEGATION_CERT_SPX)
        );
        let chain = ManifestExtDelegationChainSpx::from_bytes(&self.data.bytes[offset..self.size])?;
        Ok(Some((offset, chain)))
    }

    /// Signs all tiers (`0..cert_count`) of the packed `DLGC` delegation chain in-place using
    /// canonical detached Option 2 preimages (`"OT-DLGC-v1\0\0" || ...`).
    ///
    /// When `cert_count == 2`, `certs[0]` is signed FIRST so all 252 bytes of `certs[0]`
    /// (including its finalized `issuer_signature` and `issuer_key_id`) are hashed into `certs[1]`'s
    /// preimage.
    ///
    /// For Hybrid SPX chains (`H+Pu`/`H+S2`), pass `root_spx_pub` so `certs[0].issuer_key_id` is
    /// derived/checked as `root_ecdsa.x[0] ^ root_spx.data[0]`.
    pub fn sign_delegation_chain_ecdsa(
        &mut self,
        issuer_keys: &[&EcdsaPrivateKey],
        root_spx_pub: Option<&SpxPublicKey>,
    ) -> Result<()> {
        let tiers: Vec<Option<&EcdsaPrivateKey>> = issuer_keys.iter().copied().map(Some).collect();
        self.sign_delegation_chain_ecdsa_tiers(&tiers, root_spx_pub)
    }

    /// Signs selected tiers of the packed `DLGC` chain in-place; `None` entries keep pre-signed
    /// signatures (which must already be non-zero).
    pub fn sign_delegation_chain_ecdsa_tiers(
        &mut self,
        issuer_keys: &[Option<&EcdsaPrivateKey>],
        root_spx_pub: Option<&SpxPublicKey>,
    ) -> Result<()> {
        let (dlgc_offset, mut dlgc) = self
            .get_delegation_chain()?
            .context("Image does not contain a DLGC delegation chain")?;
        validate_delegation_chain(&dlgc, /*require_signed=*/ false)?;
        let dlgs_opt = self.get_delegation_chain_spx()?.map(|(_, c)| c);

        let depth = dlgc.cert_count as usize;
        ensure!(
            issuer_keys.len() == depth,
            "Expected {} ECDSA issuer key entries for depth-{} chain (got {})",
            depth,
            depth,
            issuer_keys.len()
        );

        let is_hybrid = delegation_cert_alg_spx_domain(dlgc.certs[0].delegate_key_alg)?.is_some();
        if is_hybrid {
            let dlgs = dlgs_opt.as_ref().context(
                "Hybrid SPX delegation chain requires DLGS companion container in entries[9]",
            )?;
            ensure!(
                dlgs.cert_count == dlgc.cert_count,
                "DLGS cert_count ({}) does not match DLGC cert_count ({})",
                dlgs.cert_count,
                dlgc.cert_count
            );
        } else {
            ensure!(
                dlgs_opt.is_none(),
                "ECDSA-only delegation chain must not carry a DLGS container in entries[9]"
            );
        }

        for (t, issuer_key_opt) in issuer_keys.iter().enumerate().take(depth) {
            let spx_key_opt: Option<[u8; 32]> = if let Some(ref dlgs) = dlgs_opt {
                let mut k = [0u8; 32];
                k.copy_from_slice(dlgs.entries[t].delegate_spx_key.as_bytes());
                Some(k)
            } else {
                None
            };

            if let Some(priv_key) = *issuer_key_opt {
                let issuer_raw_pk = EcdsaRawPublicKey::try_from(&priv_key.public_key())?;
                if t == 1 {
                    let parent_pk_bytes = dlgc.certs[0].delegate_public_key.as_bytes();
                    ensure!(
                        issuer_raw_pk.to_vec()?.as_slice() == parent_pk_bytes,
                        "Tier-1 ECDSA issuer key does not match certs[0].delegate_public_key"
                    );
                }

                let expected_key_id = if is_hybrid {
                    let spx_word0 = if t == 0 {
                        let root_spx = root_spx_pub.context(
                            "Hybrid SPX Tier-0 ECDSA signing requires root SPX public key to derive issuer_key_id",
                        )?;
                        u32::from_le_bytes(root_spx.as_bytes()[0..4].try_into().unwrap())
                    } else {
                        dlgs_opt.as_ref().unwrap().entries[0].delegate_spx_key.data[0]
                    };
                    issuer_raw_pk.key_id()? ^ spx_word0
                } else {
                    issuer_raw_pk.key_id()?
                };

                if dlgc.certs[t].issuer_key_id == 0 {
                    dlgc.certs[t].issuer_key_id = expected_key_id;
                } else {
                    ensure!(
                        dlgc.certs[t].issuer_key_id == expected_key_id,
                        "certs[{t}].issuer_key_id (0x{:08x}) does not match expected issuer key ID (0x{:08x})",
                        dlgc.certs[t].issuer_key_id,
                        expected_key_id
                    );
                }

                // Sign certs[0] before certs[1] so certs[0]'s finalized bytes (with signature)
                // are hashed into certs[1]'s canonical preimage.
                let parent_bytes = if t == 1 {
                    Some(dlgc.certs[0].as_bytes())
                } else {
                    None
                };
                let preimage = delegation_cert_preimage(
                    dlgc.certs[t].as_bytes(),
                    parent_bytes,
                    spx_key_opt.as_ref(),
                );
                let digest = Sha256Digest::hash(&preimage);
                let sig = priv_key.sign(&digest)?;
                dlgc.certs[t].issuer_signature = SigverifyEcdsaP256Signature {
                    r: le_bytes_to_word_arr(&sig.r)?,
                    s: le_bytes_to_word_arr(&sig.s)?,
                };
            } else {
                ensure!(
                    !is_ecdsa_signature_zero(&dlgc.certs[t].issuer_signature),
                    "Pre-signed certs[{t}] has an all-zero issuer_signature"
                );
            }
        }

        let updated = dlgc.to_vec()?;
        let end = dlgc_offset
            .checked_add(updated.len())
            .ok_or(ImageError::ExtensionOverflow)?;
        self.data
            .bytes
            .get_mut(dlgc_offset..end)
            .ok_or(ImageError::ExtensionOverflow)?
            .copy_from_slice(&updated);

        Ok(())
    }

    /// Signs all tiers (`0..cert_count`) of the packed `DLGS` companion container in-place
    /// using the canonical detached preimage and the SPX domain matching `delegate_key_alg`.
    pub fn sign_delegation_chain_spx(&mut self, issuer_spx_keys: &[&SpxSecretKey]) -> Result<()> {
        let tiers: Vec<Option<&SpxSecretKey>> = issuer_spx_keys.iter().copied().map(Some).collect();
        self.sign_delegation_chain_spx_tiers(&tiers)
    }

    /// Signs selected tiers of the packed `DLGS` container in-place; `None` entries keep
    /// pre-signed SPX signatures (which must already be non-zero).
    pub fn sign_delegation_chain_spx_tiers(
        &mut self,
        issuer_spx_keys: &[Option<&SpxSecretKey>],
    ) -> Result<()> {
        let (_, dlgc) = self
            .get_delegation_chain()?
            .context("Image does not contain a DLGC delegation chain")?;
        let (dlgs_offset, mut dlgs) = self
            .get_delegation_chain_spx()?
            .context("Image does not contain a DLGS delegation companion container")?;

        let depth = dlgc.cert_count as usize;
        ensure!(
            dlgs.cert_count as usize == depth,
            "DLGS cert_count ({}) does not match DLGC cert_count ({})",
            dlgs.cert_count,
            depth
        );
        ensure!(
            issuer_spx_keys.len() == depth,
            "Expected {} SPX issuer key entries for depth-{} chain (got {})",
            depth,
            depth,
            issuer_spx_keys.len()
        );

        for (t, spx_sk_opt) in issuer_spx_keys.iter().enumerate().take(depth) {
            let domain = delegation_cert_alg_spx_domain(dlgc.certs[t].delegate_key_alg)?
                .with_context(|| {
                    format!(
                        "certs[{t}].delegate_key_alg (0x{:08x}) is not a Hybrid SPX algorithm",
                        dlgc.certs[t].delegate_key_alg
                    )
                })?;

            if t == 1 {
                ensure!(
                    !is_ecdsa_signature_zero(&dlgc.certs[0].issuer_signature),
                    "certs[0] must be ECDSA-signed before signing Tier-2 DLGS entry"
                );
            }

            if let Some(spx_sk) = *spx_sk_opt {
                let spx_pk = SpxPublicKey::from(spx_sk);
                if t == 1 {
                    ensure!(
                        spx_pk.as_bytes() == dlgs.entries[0].delegate_spx_key.as_bytes(),
                        "Tier-1 SPX issuer key does not match dlgs.entries[0].delegate_spx_key"
                    );
                }
                let mut delegate_spx_key = [0u8; 32];
                delegate_spx_key.copy_from_slice(dlgs.entries[t].delegate_spx_key.as_bytes());
                let parent_bytes = if t == 1 {
                    Some(dlgc.certs[0].as_bytes())
                } else {
                    None
                };
                let preimage = delegation_cert_preimage(
                    dlgc.certs[t].as_bytes(),
                    parent_bytes,
                    Some(&delegate_spx_key),
                );
                let sig_bytes = match domain {
                    SpxDomain::Pure | SpxDomain::None => spx_sk.sign(domain, &preimage)?,
                    SpxDomain::PreHashedSha256 => {
                        let digest = Sha256Digest::hash(&preimage);
                        spx_sk.sign(domain, digest.as_ref())?
                    }
                };
                dlgs.entries[t].signature = SigverifySpxSignature {
                    data: le_bytes_to_word_arr(&sig_bytes)?,
                };
            } else {
                ensure!(
                    !is_spx_signature_zero(&dlgs.entries[t].signature),
                    "Pre-signed dlgs.entries[{t}] has an all-zero signature"
                );
            }
        }

        let updated = dlgs.to_vec()?;
        let end = dlgs_offset
            .checked_add(updated.len())
            .ok_or(ImageError::ExtensionOverflow)?;
        self.data
            .bytes
            .get_mut(dlgs_offset..end)
            .ok_or(ImageError::ExtensionOverflow)?
            .copy_from_slice(&updated);

        Ok(())
    }

    /// Cryptographically verifies a delegated image end-to-end:
    /// Root (`manifest.pub_key`) -> Tier 1 (`certs[0]`) -> [Tier 2 (`certs[1]`)] -> Payload
    /// (`manifest.signature` and, for Hybrid SPX, `DLGS` + `entries[1]` `spx_signature`).
    pub fn verify_delegation_chain(
        &self,
        verify_ecdsa: bool,
        verify_spx: bool,
        root_spx_pub: Option<&SpxPublicKey>,
        spx_hash_reversal_bug: bool,
    ) -> Result<()> {
        let manifest = self.borrow_manifest()?;
        validate_manifest_selector_bits(manifest.usage_constraints.selector_bits)?;
        self.check_delegation_extension_slots()?;

        let (dlgc_offset, dlgc) = self
            .get_delegation_chain()?
            .context("Image does not contain a DLGC delegation chain")?;
        let dlgc_size = ManifestExtDelegationChain::HEADER_SIZE
            + dlgc.certs.len() * ManifestExtDelegationChain::CERT_SIZE;
        let dlgc_end = dlgc_offset
            .checked_add(dlgc_size)
            .ok_or(ImageError::ExtensionOverflow)?;
        ensure!(
            dlgc_end <= manifest.signed_region_end as usize,
            "DLGC container (0x{dlgc_offset:x}..0x{dlgc_end:x}) extends past signed_region_end (0x{:x})",
            manifest.signed_region_end
        );

        validate_delegation_chain(&dlgc, /*require_signed=*/ true)?;

        // Check leaf constraints against payload manifest fields.
        let leaf = dlgc.certs.last().unwrap();
        ensure!(
            manifest.identifier == leaf.constraints.target_identifier,
            "Manifest identifier (0x{:08x}) does not match leaf target_identifier (0x{:08x})",
            manifest.identifier,
            leaf.constraints.target_identifier
        );
        ensure!(
            manifest.security_version >= leaf.constraints.min_security_version
                && manifest.security_version <= leaf.constraints.max_security_version,
            "Manifest security_version ({}) outside leaf bounds [{}..={}]",
            manifest.security_version,
            leaf.constraints.min_security_version,
            leaf.constraints.max_security_version
        );
        ensure!(
            manifest.max_key_version <= leaf.constraints.max_security_version,
            "Manifest max_key_version ({}) exceeds leaf max_security_version ({})",
            manifest.max_key_version,
            leaf.constraints.max_security_version
        );
        let req_sel = leaf.constraints.required_selector_bits
            & DELEGATION_REQUIRED_SELECTOR_BITS_HARDWARE_MASK;
        let bound_sel = (leaf.constraints.usage_constraint
            | manifest.usage_constraints.selector_bits)
            & DELEGATION_USAGE_CONSTRAINT_HARDWARE_MASK;
        ensure!(
            (bound_sel & req_sel) == req_sel,
            "Manifest selector_bits (0x{:03x}) and cert usage_constraint (0x{:03x}) do not satisfy required_selector_bits (0x{:03x})",
            manifest.usage_constraints.selector_bits,
            leaf.constraints.usage_constraint,
            req_sel
        );

        let spx_domain = delegation_cert_alg_spx_domain(dlgc.certs[0].delegate_key_alg)?;
        let dlgs_opt = self.get_delegation_chain_spx()?;
        let dlgs = match (&spx_domain, dlgs_opt) {
            (Some(_), Some((dlgs_offset, dlgs))) => {
                let dlgs_size = ManifestExtDelegationChainSpx::HEADER_SIZE
                    + dlgs.entries.len() * ManifestExtDelegationChainSpx::ENTRY_SIZE;
                let dlgs_end = dlgs_offset
                    .checked_add(dlgs_size)
                    .ok_or(ImageError::ExtensionOverflow)?;
                ensure!(
                    dlgs_offset >= manifest.signed_region_end as usize,
                    "DLGS container (0x{dlgs_offset:x}) must be placed at or after signed_region_end (0x{:x})",
                    manifest.signed_region_end
                );
                ensure!(
                    dlgs_end <= manifest.length as usize,
                    "DLGS container overflows manifest.length (0x{:x})",
                    manifest.length
                );
                ensure!(
                    dlgs.cert_count == dlgc.cert_count,
                    "DLGS cert_count ({}) != DLGC cert_count ({})",
                    dlgs.cert_count,
                    dlgc.cert_count
                );
                for (t, entry) in dlgs.entries.iter().enumerate() {
                    ensure!(
                        !is_spx_signature_zero(&entry.signature),
                        "DLGS entry[{t}] has an all-zero signature"
                    );
                }
                // Hybrid SPX delegation must NOT attach Leaf SPX key into entries[0].
                let spx_key_slot = manifest.extensions.entries[0];
                ensure!(
                    spx_key_slot.identifier == 0 && spx_key_slot.offset == 0,
                    "Hybrid SPX delegated image must not populate entries[0] (spx_key)"
                );
                Some(dlgs)
            }
            (Some(_), None) => {
                bail!(
                    "Hybrid SPX delegation chain requires DLGS companion container in entries[9]"
                );
            }
            (None, Some(_)) => {
                bail!("ECDSA-only delegation chain must not carry a DLGS container in entries[9]");
            }
            (None, None) => None,
        };

        // Load Tier-0 Root ECDSA public key from manifest.pub_key (Decision D2).
        let root_ecdsa_raw =
            EcdsaRawPublicKey::read(&mut std::io::Cursor::new(manifest.pub_key.as_bytes()))?;
        let root_ecdsa_pk = EcdsaPublicKey::try_from(&root_ecdsa_raw)
            .context("Invalid Tier-0 Root ECDSA public key in manifest.pub_key")?;
        let depth = dlgc.cert_count as usize;

        // Precompute canonical detached preimages for every tier.
        let mut preimages: Vec<Vec<u8>> = Vec::with_capacity(depth);
        for t in 0..depth {
            let parent_bytes = if t == 1 {
                Some(dlgc.certs[0].as_bytes())
            } else {
                None
            };
            let spx_key_opt: Option<[u8; 32]> = dlgs.as_ref().map(|d| {
                let mut k = [0u8; 32];
                k.copy_from_slice(d.entries[t].delegate_spx_key.as_bytes());
                k
            });
            preimages.push(delegation_cert_preimage(
                dlgc.certs[t].as_bytes(),
                parent_bytes,
                spx_key_opt.as_ref(),
            ));
        }

        if verify_ecdsa {
            // Check Tier-0 issuer_key_id unconditionally for ECDSA-only chains and whenever
            // root_spx_pub is available for Hybrid SPX chains.
            match (&spx_domain, root_spx_pub) {
                (Some(_), Some(root_spx)) => {
                    let expected_id = root_ecdsa_raw.key_id()?
                        ^ u32::from_le_bytes(root_spx.as_bytes()[0..4].try_into().unwrap());
                    ensure!(
                        dlgc.certs[0].issuer_key_id == expected_id,
                        "certs[0].issuer_key_id (0x{:08x}) != root hybrid key ID (0x{:08x})",
                        dlgc.certs[0].issuer_key_id,
                        expected_id
                    );
                }
                (Some(_), None) => {}
                (None, _) => {
                    let expected_id = root_ecdsa_raw.key_id()?;
                    ensure!(
                        dlgc.certs[0].issuer_key_id == expected_id,
                        "certs[0].issuer_key_id (0x{:08x}) != root ECDSA key ID (0x{:08x})",
                        dlgc.certs[0].issuer_key_id,
                        expected_id
                    );
                }
            }

            // Verify Tier-0 cert ECDSA signature with Root ECDSA public key.
            let cert0_sig = EcdsaRawSignature::read(&mut std::io::Cursor::new(
                dlgc.certs[0].issuer_signature.as_bytes(),
            ))?;
            root_ecdsa_pk
                .verify(&Sha256Digest::hash(&preimages[0]), &cert0_sig)
                .context("Tier-0 delegation certificate ECDSA signature verification failed")?;

            // If depth == 2, verify Tier-1 cert ECDSA signature with certs[0].delegate_public_key.
            if depth == 2 {
                let expected_t1_id = if let Some(ref d) = dlgs {
                    dlgc.certs[0].delegate_public_key.x[0] ^ d.entries[0].delegate_spx_key.data[0]
                } else {
                    dlgc.certs[0].delegate_public_key.x[0]
                };
                ensure!(
                    dlgc.certs[1].issuer_key_id == expected_t1_id,
                    "certs[1].issuer_key_id (0x{:08x}) != certs[0] delegate key ID (0x{:08x})",
                    dlgc.certs[1].issuer_key_id,
                    expected_t1_id
                );
                let interm_pk = ecdsa_pub_from_struct(&dlgc.certs[0].delegate_public_key)
                    .context("Invalid Intermediate ECDSA public key in certs[0]")?;
                let cert1_sig = EcdsaRawSignature::read(&mut std::io::Cursor::new(
                    dlgc.certs[1].issuer_signature.as_bytes(),
                ))?;
                interm_pk
                    .verify(&Sha256Digest::hash(&preimages[1]), &cert1_sig)
                    .context("Tier-1 delegation certificate ECDSA signature verification failed")?;
            }

            // Verify payload ECDSA signature with Leaf certs[last].delegate_public_key.
            let leaf_pk = ecdsa_pub_from_struct(&leaf.delegate_public_key)
                .context("Invalid Leaf ECDSA public key in delegation chain")?;
            let payload_sig =
                EcdsaRawSignature::read(&mut std::io::Cursor::new(manifest.signature.as_bytes()))?;
            let payload_digest = self.compute_digest()?;
            leaf_pk
                .verify(&payload_digest, &payload_sig)
                .context("Delegated payload ECDSA signature verification failed")?;
        }

        if verify_spx {
            let domain = spx_domain
                .context("SPX verification requested, but delegation chain is ECDSA-only")?;
            let dlgs = dlgs.as_ref().context("Missing DLGS companion container")?;
            let root_spx = root_spx_pub.context(
                "Hybrid SPX delegated verification requires --root-spx-key to verify Tier-0 DLGS signature",
            )?;

            // Verify Tier-0 issuer_key_id matches Root ECDSA ^ Root SPX.
            let expected_id = root_ecdsa_raw.key_id()?
                ^ u32::from_le_bytes(root_spx.as_bytes()[0..4].try_into().unwrap());
            ensure!(
                dlgc.certs[0].issuer_key_id == expected_id,
                "certs[0].issuer_key_id (0x{:08x}) != root hybrid key ID (0x{:08x})",
                dlgc.certs[0].issuer_key_id,
                expected_id
            );

            // Verify Tier-0 DLGS entry with Root SPX key.
            verify_spx_message(
                root_spx,
                domain,
                dlgs.entries[0].signature.as_bytes(),
                &preimages[0],
                false,
            )
            .context("Tier-0 delegation certificate SPX signature verification failed")?;

            // If depth == 2, verify Tier-1 DLGS entry with dlgs.entries[0].delegate_spx_key.
            if depth == 2 {
                let interm_spx = SpxPublicKey::from_bytes(
                    SphincsPlus::Sha2128sSimple,
                    dlgs.entries[0].delegate_spx_key.as_bytes(),
                )?;
                verify_spx_message(
                    &interm_spx,
                    domain,
                    dlgs.entries[1].signature.as_bytes(),
                    &preimages[1],
                    false,
                )
                .context("Tier-1 delegation certificate SPX signature verification failed")?;
            }

            // Verify payload entries[1] (`spx_signature`) with Leaf dlgs.entries[last].delegate_spx_key.
            let sig_entry = manifest.extensions.entries[1];
            ensure!(
                sig_entry.identifier == MANIFEST_EXT_ID_SPX_SIGNATURE && sig_entry.offset != 0,
                "Hybrid SPX delegated image missing payload spx_signature in entries[1]"
            );
            let sig_ofs = sig_entry.offset as usize;
            let hdr_size = size_of::<ManifestExtHeader>();
            let sig_ext_size = hdr_size + size_of::<SigverifySpxSignature>();
            let hdr_end = sig_ofs
                .checked_add(hdr_size)
                .ok_or(ImageError::ExtensionOverflow)?;
            let sig_end = sig_ofs
                .checked_add(sig_ext_size)
                .ok_or(ImageError::ExtensionOverflow)?;
            ensure!(
                sig_ofs.is_multiple_of(4)
                    && sig_ofs >= manifest.signed_region_end as usize
                    && sig_end <= manifest.length as usize,
                "Payload spx_signature extension misaligned or out of unsigned bounds"
            );
            let hdr = ManifestExtHeader::read_from_bytes(&self.data.bytes[sig_ofs..hdr_end])
                .map_err(|_| ImageError::Parse)?;
            ensure!(
                hdr.identifier == MANIFEST_EXT_ID_SPX_SIGNATURE
                    && hdr.name == MANIFEST_EXT_NAME_SPX_SIGNATURE,
                "Invalid header ID or name in payload spx_signature extension"
            );
            let payload_spx_sig = &self.data.bytes[hdr_end..sig_end];
            let leaf_spx = SpxPublicKey::from_bytes(
                SphincsPlus::Sha2128sSimple,
                dlgs.entries[depth - 1].delegate_spx_key.as_bytes(),
            )?;
            self.map_signed_region(|region| {
                verify_spx_message(
                    &leaf_spx,
                    domain,
                    payload_spx_sig,
                    region,
                    spx_hash_reversal_bug,
                )
            })?
            .context("Delegated payload SPX signature verification failed")?;
        }

        Ok(())
    }
}

fn ecdsa_pub_from_struct(pk: &SigverifyEcdsaP256PublicKey) -> Result<EcdsaPublicKey> {
    let raw = EcdsaRawPublicKey::read(&mut std::io::Cursor::new(pk.as_bytes()))?;
    Ok(EcdsaPublicKey::try_from(&raw)?)
}

fn verify_spx_message(
    pk: &SpxPublicKey,
    domain: SpxDomain,
    sig: &[u8],
    msg: &[u8],
    spx_hash_reversal_bug: bool,
) -> Result<()> {
    let prepared = match domain {
        SpxDomain::PreHashedSha256 => Cow::from(if spx_hash_reversal_bug {
            Sha256Digest::hash(msg).to_vec_rev()
        } else {
            Sha256Digest::hash(msg).to_vec()
        }),
        _ => Cow::from(msg),
    };
    pk.verify(domain, sig, &prepared)?;
    Ok(())
}

impl SubImage<'_> {
    /// Operates on the signed region of the image.
    pub fn map_signed_region<F, R>(&self, f: F) -> Result<R>
    where
        F: FnOnce(&[u8]) -> R,
    {
        let end = self.manifest.signed_region_end;
        let region = self
            .data
            .get(offset_of!(Manifest, usage_constraints)..end as usize)
            .ok_or(ImageError::BadSignedRegionEnd(end))?;
        Ok(f(region))
    }

    /// Compute the SHA256 digest for the signed portion of the `Image`.
    pub fn compute_digest(&self) -> Result<Sha256Digest> {
        self.map_signed_region(|v| Sha256Digest::hash(v))
    }

    /// Decodes all present manifest extensions (including packed `DLGC` and `DLGS` containers)
    /// into `ManifestExtEntrySpec` items for display/inspection (e.g. `image manifest show`).
    pub fn extract_extension_params(&self) -> Result<Vec<ManifestExtEntrySpec>> {
        let mut sorted_offsets: Vec<usize> = self
            .manifest
            .extensions
            .entries
            .iter()
            .filter(|e| e.identifier != 0 && e.offset != 0)
            .map(|e| e.offset as usize)
            .collect();
        sorted_offsets.sort_unstable();

        let mut params = Vec::new();
        for entry in &self.manifest.extensions.entries {
            if entry.identifier == 0 || entry.offset == 0 {
                continue;
            }
            let start = entry.offset as usize;
            ensure!(start < self.data.len(), ImageError::ExtensionOverflow);
            let end = sorted_offsets
                .iter()
                .copied()
                .find(|&o| o > start)
                .unwrap_or(self.data.len())
                .min(self.data.len());
            let parsed = ManifestExtEntry::parse(entry.identifier, &self.data[start..end])?;
            params.push(ManifestExtEntrySpec::try_from(&parsed)?);
        }
        Ok(params)
    }
}

impl ImageAssembler {
    /// Creates an `ImageAssembler` with a given `size` and mirroring parameters.
    pub fn with_params(size: usize, mirrored: bool) -> Self {
        ImageAssembler {
            size,
            mirrored,
            ..Default::default()
        }
    }

    /// Creates an `ImageAssembler` with default parameters for OpenTitan: a 1MiB image which is mirrored.
    pub fn new() -> Self {
        Self::with_params(0x100000, true)
    }

    /// Parse a list of strings into chunks to be assembled.
    /// Each string may be a filename or a filename@offset describing where in the assembled image the contents of the file should appear.
    /// The offset is an integer expressed in any of the bases accepted by [`ParseInt`].
    pub fn parse(&mut self, chunks: &[impl AsRef<str>]) -> Result<()> {
        for chunk in chunks {
            if let Some((file, offset)) = chunk.as_ref().split_once('@') {
                self.chunks.push(ImageChunk::Offset(
                    PathBuf::from(file),
                    usize::from_str(offset)?,
                ));
            } else {
                self.chunks
                    .push(ImageChunk::Concat(PathBuf::from(chunk.as_ref())));
            }
        }
        Ok(())
    }

    // Read a file into a buffer.  Ensure the entire file is read.
    fn read(path: &Path, buf: &mut [u8]) -> Result<usize> {
        let mut file = File::open(path)?;
        let len = file.metadata()?.len() as usize;
        ensure!(len <= buf.len(), ImageError::IncompleteRead(len, buf.len()));
        if buf[..len].iter().any(|&c| c != 0xff) {
            bail!("{path:?} Overlapped during image assembly");
        }
        let n = file.read(buf)?;
        ensure!(len == n, ImageError::IncompleteRead(len, n));
        Ok(n)
    }

    /// Assemble the image according to the parameters and parsed chunk specifications.
    pub fn assemble(&self) -> Result<Vec<u8>> {
        let size = if self.mirrored {
            self.size / 2
        } else {
            self.size
        };
        let mut image = vec![0xff; size];
        let mut pos = 0;
        for chunk in &self.chunks {
            match chunk {
                ImageChunk::Concat(path) => {
                    let n = Self::read(path, &mut image[pos..])?;
                    pos += n;
                }
                ImageChunk::Offset(path, offset) => {
                    let n = Self::read(path, &mut image[*offset..])?;
                    pos = offset + n;
                }
            }
        }
        if self.mirrored {
            image.extend_from_within(..size);
        }
        Ok(image)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::util::testdata;

    #[test]
    fn test_assemble_concat() -> Result<()> {
        // Test image assembly by concatenation.
        let mut image = ImageAssembler::with_params(16, false);
        image.parse(&[
            testdata("image/hello.txt").to_str().unwrap(),
            testdata("image/world.txt").to_str().unwrap(),
        ])?;
        let data = image.assemble()?;
        assert_eq!(data, b"HelloWorld\xff\xff\xff\xff\xff\xff");
        Ok(())
    }

    #[test]
    fn test_assemble_offset() -> Result<()> {
        // Test image assembly by explicit offsets.
        let mut image = ImageAssembler::with_params(16, false);
        image.parse(&[
            testdata("image/hello.txt@0").to_str().unwrap(),
            testdata("image/world.txt@0x8").to_str().unwrap(),
        ])?;
        let data = image.assemble()?;
        assert_eq!(data, b"Hello\xff\xff\xffWorld\xff\xff\xff");
        Ok(())
    }

    #[test]
    fn test_assemble_mirrored() -> Result<()> {
        // Test image assembly with mirroring.
        let mut image = ImageAssembler::with_params(20, true);
        image.parse(&[
            testdata("image/hello.txt").to_str().unwrap(),
            testdata("image/world.txt").to_str().unwrap(),
        ])?;
        let data = image.assemble()?;
        assert_eq!(data, b"HelloWorldHelloWorld");
        Ok(())
    }

    #[test]
    fn test_assemble_mirrored_offset_error() -> Result<()> {
        // Test image assembly where one of the source files isn't read completely.
        let mut image = ImageAssembler::with_params(16, true);
        image.parse(&[
            testdata("image/hello.txt@0").to_str().unwrap(),
            testdata("image/world.txt@0x5").to_str().unwrap(),
        ])?;
        let err = image.assemble().unwrap_err();
        assert_eq!(
            err.to_string(),
            "Incomplete read: expected to read 5 bytes but read 3 bytes"
        );
        Ok(())
    }

    #[test]
    fn test_load_image() {
        // Read and write back image.
        let image = Image::read_from_file(&testdata("image/test_image.bin")).unwrap();
        image
            .write_to_file(&testdata("image/test_image_out.bin"))
            .unwrap();

        // Ensure the result is identical to the original.
        let (mut orig_bytes, mut res_bytes) = (Vec::<u8>::new(), Vec::<u8>::new());
        File::open(testdata("image/test_image.bin"))
            .unwrap()
            .read_to_end(&mut orig_bytes)
            .unwrap();
        File::open(testdata("image/test_image_out.bin"))
            .unwrap()
            .read_to_end(&mut res_bytes)
            .unwrap();
        assert_eq!(orig_bytes, res_bytes);
    }

    fn make_synthetic_image(identifier: u32, security_version: u32) -> Result<(Image, Vec<u8>)> {
        let mut buf = vec![0u8; 0x1000];
        // Fill .text/.rodata region [0x400..0x1000] with deterministic non-zero payload.
        for (i, b) in buf[0x400..0x1000].iter_mut().enumerate() {
            *b = ((i * 37 + 13) & 0xff) as u8;
        }
        let code_snapshot = buf[0x400..0x1000].to_vec();
        let mut image = Image::from_buffer(&buf)?;
        {
            let m = image.borrow_manifest_mut()?;
            m.identifier = identifier;
            m.manifest_version.major = CHIP_MANIFEST_VERSION_MAJOR2;
            m.manifest_version.minor = crate::image::manifest::CHIP_MANIFEST_VERSION_MINOR1;
            m.security_version = security_version;
            m.max_key_version = security_version;
            m.code_start = 0x400;
            m.code_end = 0x1000;
            m.entry_point = 0x400;
            m.signed_region_end = 0x1000;
            m.length = 0x1000;
            m.extensions.entries[1].identifier = MANIFEST_EXT_ID_SPX_SIGNATURE;
            m.extensions.entries[8].identifier = MANIFEST_EXT_ID_DELEGATION_CERT;
            m.extensions.entries[9].identifier = MANIFEST_EXT_ID_DELEGATION_CERT_SPX;
        }
        Ok((image, code_snapshot))
    }

    fn make_delegation_cert(
        cert_type: u32,
        alg: u32,
        delegate_pk: &EcdsaPublicKey,
        target_identifier: u32,
        min_sv: u32,
        max_sv: u32,
    ) -> Result<crate::image::manifest::ManifestExtDelegationCert> {
        let raw_pk = EcdsaRawPublicKey::try_from(delegate_pk)?;
        let cert = crate::image::manifest::ManifestExtDelegationCert {
            cert_type,
            version: crate::image::manifest::DELEGATION_CERT_VERSION_1,
            delegate_key_alg: alg,
            delegate_public_key: SigverifyEcdsaP256PublicKey {
                x: le_bytes_to_word_arr(&raw_pk.x)?,
                y: le_bytes_to_word_arr(&raw_pk.y)?,
            },
            constraints: crate::image::manifest::DelegationConstraints {
                target_identifier,
                min_security_version: min_sv,
                max_security_version: max_sv,
                allowed_slots: 3,
                usage_constraint: 0x7800,
                ..Default::default()
            },
            ..Default::default()
        };
        Ok(cert)
    }

    fn make_spx_entry(
        spx_pk: &SpxPublicKey,
    ) -> Result<crate::image::manifest::ManifestExtDelegationSpxEntry> {
        Ok(crate::image::manifest::ManifestExtDelegationSpxEntry {
            delegate_spx_key: crate::image::manifest::SigverifySpxKey {
                data: le_bytes_to_word_arr(spx_pk.as_bytes())?,
            },
            signature: SigverifySpxSignature::default(),
        })
    }

    fn signed_ids_set() -> HashSet<u32> {
        HashSet::from([
            MANIFEST_EXT_ID_SPX_KEY,
            MANIFEST_EXT_ID_MLDSA87_KEY,
            MANIFEST_EXT_ID_DELEGATION_CERT,
        ])
    }

    #[test]
    fn test_delegation_tail_placement_and_immutable_offset() -> Result<()> {
        use crate::image::manifest::{
            CHIP_BL0_IDENTIFIER, DELEGATION_CERT_TYPE_INTERMEDIATE, DELEGATION_CERT_TYPE_LEAF,
            ManifestExtSpxSignature,
        };
        use crate::ownership::OwnershipKeyAlg;

        let interm_ec = EcdsaPrivateKey::new();
        let leaf_ec = EcdsaPrivateKey::new();
        let (_, interm_spx_pk) = SpxSecretKey::new_keypair(SphincsPlus::Sha2128sSimple)?;
        let (_, leaf_spx_pk) = SpxSecretKey::new_keypair(SphincsPlus::Sha2128sSimple)?;

        for depth in [1usize, 2usize] {
            let (mut image, orig_code) = make_synthetic_image(CHIP_BL0_IDENTIFIER, 1)?;
            let alg = u32::from(OwnershipKeyAlg::HybridSpxPure);
            let certs = if depth == 1 {
                vec![make_delegation_cert(
                    DELEGATION_CERT_TYPE_LEAF,
                    alg,
                    &leaf_ec.public_key(),
                    CHIP_BL0_IDENTIFIER,
                    0,
                    10,
                )?]
            } else {
                vec![
                    make_delegation_cert(
                        DELEGATION_CERT_TYPE_INTERMEDIATE,
                        alg,
                        &interm_ec.public_key(),
                        CHIP_BL0_IDENTIFIER,
                        0,
                        10,
                    )?,
                    make_delegation_cert(
                        DELEGATION_CERT_TYPE_LEAF,
                        alg,
                        &leaf_ec.public_key(),
                        CHIP_BL0_IDENTIFIER,
                        1,
                        5,
                    )?,
                ]
            };
            let spx_entries = if depth == 1 {
                vec![make_spx_entry(&leaf_spx_pk)?]
            } else {
                vec![
                    make_spx_entry(&interm_spx_pk)?,
                    make_spx_entry(&leaf_spx_pk)?,
                ]
            };

            // Add signed DLGC first, then allocate unsigned spx_signature + add unsigned DLGS.
            image.add_manifest_extension(ManifestExtEntry::new_delegation_chain_entry(certs)?)?;
            image.allocate_manifest_extension(
                MANIFEST_EXT_ID_SPX_SIGNATURE,
                size_of::<ManifestExtSpxSignature>(),
            )?;
            image.add_manifest_extension(ManifestExtEntry::new_delegation_chain_spx_entry(
                spx_entries,
            )?)?;
            image.update_length()?;
            image.update_signed_region(&signed_ids_set())?;
            image.drop_null_extensions()?;

            let m = image.borrow_manifest()?;
            // .text/.rodata & code_start/code_end MUST NOT shift by even 1 byte!
            assert_eq!(m.code_start, 0x400);
            assert_eq!(m.code_end, 0x1000);
            assert_eq!(&image.bytes()[0x400..0x1000], orig_code.as_slice());

            // entries[8] (DLGC) is 4B-aligned at tail of signed region, strictly <= signed_region_end.
            let dlgc_e = m.extensions.entries[MANIFEST_EXT_TABLE_ENTRY_DELEGATION_CHAIN];
            assert_eq!(dlgc_e.identifier, MANIFEST_EXT_ID_DELEGATION_CERT);
            assert_eq!(dlgc_e.offset, 0x1000);
            assert_eq!(dlgc_e.offset % 4, 0);
            let expected_dlgc_len = if depth == 1 { 264u32 } else { 516u32 };
            assert!(dlgc_e.offset + expected_dlgc_len <= m.signed_region_end);
            assert_eq!(m.signed_region_end, dlgc_e.offset + expected_dlgc_len);

            // entries[9] (DLGS) is 4B-aligned after signed_region_end and <= length.
            let dlgs_e = m.extensions.entries[MANIFEST_EXT_TABLE_ENTRY_DELEGATION_CHAIN_PQ];
            assert_eq!(dlgs_e.identifier, MANIFEST_EXT_ID_DELEGATION_CERT_SPX);
            assert_eq!(dlgs_e.offset % 4, 0);
            assert!(dlgs_e.offset >= m.signed_region_end);
            let expected_dlgs_len = if depth == 1 { 7900u32 } else { 15788u32 };
            assert!(dlgs_e.offset + expected_dlgs_len <= m.length);
            assert_eq!(m.length as usize, image.size);

            // entries[0] (spx_key) MUST remain empty.
            assert_eq!(m.extensions.entries[0].identifier, 0);
            assert_eq!(m.extensions.entries[0].offset, 0);
        }
        Ok(())
    }

    #[test]
    fn test_delegation_sign_verify_tier1_tier2_ecdsa() -> Result<()> {
        use crate::image::manifest::{
            CHIP_ROM_EXT_IDENTIFIER, DELEGATION_CERT_TYPE_INTERMEDIATE, DELEGATION_CERT_TYPE_LEAF,
        };
        use crate::ownership::{ApplicationKeyDomain, OwnershipKeyAlg};

        // Three strictly distinct ECDSA keypairs (Root != Interm != Leaf).
        let root_ec = EcdsaPrivateKey::new();
        let interm_ec = EcdsaPrivateKey::new();
        let leaf_ec = EcdsaPrivateKey::new();
        let root_raw_pk = EcdsaRawPublicKey::try_from(&root_ec.public_key())?;
        let interm_raw_pk = EcdsaRawPublicKey::try_from(&interm_ec.public_key())?;
        let leaf_raw_pk = EcdsaRawPublicKey::try_from(&leaf_ec.public_key())?;
        assert_ne!(root_raw_pk, interm_raw_pk);
        assert_ne!(interm_raw_pk, leaf_raw_pk);
        assert_ne!(root_raw_pk, leaf_raw_pk);

        let alg = u32::from(OwnershipKeyAlg::EcdsaP256);

        // --- Depth 1 (Root -> Leaf -> ROM_EXT) ---
        {
            let (mut img, _) = make_synthetic_image(CHIP_ROM_EXT_IDENTIFIER, 2)?;
            img.update_ecdsa_public_key(root_raw_pk.clone())?;
            let mut cert0 = make_delegation_cert(
                DELEGATION_CERT_TYPE_LEAF,
                alg,
                &leaf_ec.public_key(),
                CHIP_ROM_EXT_IDENTIFIER,
                1,
                5,
            )?;
            cert0.constraints.key_domain = u32::from(ApplicationKeyDomain::Prod);
            img.add_manifest_extension(ManifestExtEntry::new_delegation_chain_entry(vec![cert0])?)?;
            img.update_length()?;
            img.update_signed_region(&signed_ids_set())?;
            img.drop_null_extensions()?;

            // Sign DLGC first (inside signed region), then sign payload with Leaf key.
            img.sign_delegation_chain_ecdsa(&[&root_ec], None)?;
            let digest = img.compute_digest()?;
            img.update_ecdsa_signature(leaf_ec.sign(&digest)?)?;

            // Decision D2: manifest.pub_key MUST hold Tier-0 Root PK matching certs[0].issuer_key_id.
            let m = img.borrow_manifest()?;
            assert_eq!(m.pub_key.as_bytes(), root_raw_pk.to_vec()?.as_slice());
            let (_, dlgc) = img.get_delegation_chain()?.unwrap();
            assert_eq!(dlgc.certs[0].issuer_key_id, root_raw_pk.key_id()?);

            // Full chain verification passes.
            img.verify_delegation_chain(true, false, None, false)?;

            // C3-M1: Passing an extraneous root_spx_pub on an ECDSA-only chain MUST still enforce
            // certs[0].issuer_key_id == root_ecdsa_raw.key_id().
            let (_, dummy_spx_pk) = SpxSecretKey::new_keypair(SphincsPlus::Sha2128sSimple)?;
            img.verify_delegation_chain(true, false, Some(&dummy_spx_pk), false)?;
            let mut bad_id_img = Image::from_buffer(img.bytes())?;
            let (dlgc_ofs, _) = bad_id_img.get_delegation_chain()?.unwrap();
            // certs[0].issuer_key_id is at dlgc_ofs + 12 + 8.
            bad_id_img.data.bytes[dlgc_ofs + 12 + 8] ^= 0x01;
            assert!(
                bad_id_img
                    .verify_delegation_chain(true, false, Some(&dummy_spx_pk), false)
                    .is_err()
            );

            // Round-trip via Image::from_buffer + SubImage::extract_extension_params.
            let reloaded = Image::from_buffer(img.bytes())?;
            let subs = reloaded.subimages()?;
            assert_eq!(subs.len(), 1);
            let extracted = subs[0].extract_extension_params()?;
            assert_eq!(extracted.len(), 1);
            assert!(matches!(
                extracted[0],
                ManifestExtEntrySpec::DelegationChain { ref certs, .. } if certs.len() == 1
            ));
        }

        // --- Depth 2 (Root -> Interm -> Leaf -> ROM_EXT) ---
        {
            let (mut img, _) = make_synthetic_image(CHIP_ROM_EXT_IDENTIFIER, 3)?;
            img.update_ecdsa_public_key(root_raw_pk.clone())?;
            let mut cert0 = make_delegation_cert(
                DELEGATION_CERT_TYPE_INTERMEDIATE,
                alg,
                &interm_ec.public_key(),
                CHIP_ROM_EXT_IDENTIFIER,
                1,
                10,
            )?;
            cert0.constraints.key_domain = u32::from(ApplicationKeyDomain::Prod);
            let mut cert1 = make_delegation_cert(
                DELEGATION_CERT_TYPE_LEAF,
                alg,
                &leaf_ec.public_key(),
                CHIP_ROM_EXT_IDENTIFIER,
                2,
                5,
            )?;
            cert1.constraints.key_domain = u32::from(ApplicationKeyDomain::Dev);
            img.add_manifest_extension(ManifestExtEntry::new_delegation_chain_entry(vec![
                cert0, cert1,
            ])?)?;
            img.update_length()?;
            img.update_signed_region(&signed_ids_set())?;
            img.drop_null_extensions()?;

            img.sign_delegation_chain_ecdsa(&[&root_ec, &interm_ec], None)?;
            let digest = img.compute_digest()?;
            img.update_ecdsa_signature(leaf_ec.sign(&digest)?)?;

            img.verify_delegation_chain(true, false, None, false)?;

            // Tampering certs[0].issuer_signature MUST invalidate certs[1] (Tier-2 parent hash binding),
            // even if payload signature were recomputed!
            let mut tampered = Image::from_buffer(img.bytes())?;
            let (dlgc_ofs, _) = tampered.get_delegation_chain()?.unwrap();
            // certs[0].issuer_signature starts at dlgc_ofs + 12 + 188.
            tampered.data.bytes[dlgc_ofs + 12 + 188] ^= 0x01;
            let new_digest = tampered.compute_digest()?;
            tampered.update_ecdsa_signature(leaf_ec.sign(&new_digest)?)?;
            assert!(
                tampered
                    .verify_delegation_chain(true, false, None, false)
                    .is_err()
            );

            // Also verify directly that certs[1] signature fails against tampered certs[0]!
            let (_, t_dlgc) = tampered.get_delegation_chain()?.unwrap();
            let p1 = delegation_cert_preimage(
                t_dlgc.certs[1].as_bytes(),
                Some(t_dlgc.certs[0].as_bytes()),
                None,
            );
            let sig1 = EcdsaRawSignature::read(&mut std::io::Cursor::new(
                t_dlgc.certs[1].issuer_signature.as_bytes(),
            ))?;
            assert!(
                interm_ec
                    .public_key()
                    .verify(&Sha256Digest::hash(&p1), &sig1)
                    .is_err()
            );
        }

        Ok(())
    }

    #[test]
    fn test_delegation_sign_verify_tier1_tier2_hybrid_spx() -> Result<()> {
        use crate::image::manifest::{
            CHIP_BL0_IDENTIFIER, DELEGATION_CERT_TYPE_INTERMEDIATE, DELEGATION_CERT_TYPE_LEAF,
            ManifestExtSpxSignature,
        };
        use crate::ownership::OwnershipKeyAlg;

        // Three strictly distinct ECDSA + SPX keypairs (Root != Interm != Leaf).
        let root_ec = EcdsaPrivateKey::new();
        let interm_ec = EcdsaPrivateKey::new();
        let leaf_ec = EcdsaPrivateKey::new();
        let root_raw_pk = EcdsaRawPublicKey::try_from(&root_ec.public_key())?;

        let (root_spx_sk, root_spx_pk) = SpxSecretKey::new_keypair(SphincsPlus::Sha2128sSimple)?;
        let (interm_spx_sk, interm_spx_pk) =
            SpxSecretKey::new_keypair(SphincsPlus::Sha2128sSimple)?;
        let (leaf_spx_sk, leaf_spx_pk) = SpxSecretKey::new_keypair(SphincsPlus::Sha2128sSimple)?;

        for (alg, domain) in [
            (u32::from(OwnershipKeyAlg::HybridSpxPure), SpxDomain::Pure),
            (
                u32::from(OwnershipKeyAlg::HybridSpxPrehash),
                SpxDomain::PreHashedSha256,
            ),
        ] {
            for depth in [1usize, 2usize] {
                let (mut img, _) = make_synthetic_image(CHIP_BL0_IDENTIFIER, 2)?;
                img.update_ecdsa_public_key(root_raw_pk.clone())?;

                let certs = if depth == 1 {
                    vec![make_delegation_cert(
                        DELEGATION_CERT_TYPE_LEAF,
                        alg,
                        &leaf_ec.public_key(),
                        CHIP_BL0_IDENTIFIER,
                        0,
                        10,
                    )?]
                } else {
                    vec![
                        make_delegation_cert(
                            DELEGATION_CERT_TYPE_INTERMEDIATE,
                            alg,
                            &interm_ec.public_key(),
                            CHIP_BL0_IDENTIFIER,
                            0,
                            10,
                        )?,
                        make_delegation_cert(
                            DELEGATION_CERT_TYPE_LEAF,
                            alg,
                            &leaf_ec.public_key(),
                            CHIP_BL0_IDENTIFIER,
                            1,
                            5,
                        )?,
                    ]
                };
                let spx_entries = if depth == 1 {
                    vec![make_spx_entry(&leaf_spx_pk)?]
                } else {
                    vec![
                        make_spx_entry(&interm_spx_pk)?,
                        make_spx_entry(&leaf_spx_pk)?,
                    ]
                };

                img.add_manifest_extension(ManifestExtEntry::new_delegation_chain_entry(certs)?)?;
                img.allocate_manifest_extension(
                    MANIFEST_EXT_ID_SPX_SIGNATURE,
                    size_of::<ManifestExtSpxSignature>(),
                )?;
                img.add_manifest_extension(ManifestExtEntry::new_delegation_chain_spx_entry(
                    spx_entries,
                )?)?;
                img.update_length()?;
                img.update_signed_region(&signed_ids_set())?;
                img.drop_null_extensions()?;

                // Sign DLGC (ECDSA) first so certs[0].issuer_signature is finalized, then DLGS (SPX).
                if depth == 1 {
                    img.sign_delegation_chain_ecdsa(&[&root_ec], Some(&root_spx_pk))?;
                    img.sign_delegation_chain_spx(&[&root_spx_sk])?;
                } else {
                    img.sign_delegation_chain_ecdsa(&[&root_ec, &interm_ec], Some(&root_spx_pk))?;
                    img.sign_delegation_chain_spx(&[&root_spx_sk, &interm_spx_sk])?;
                }

                // Sign payload with Leaf ECDSA + Leaf SPX keys.
                let digest = img.compute_digest()?;
                img.update_ecdsa_signature(leaf_ec.sign(&digest)?)?;
                let payload_spx_sig = match domain {
                    SpxDomain::Pure => img.map_signed_region(|b| leaf_spx_sk.sign(domain, b))??,
                    SpxDomain::PreHashedSha256 => leaf_spx_sk.sign(domain, digest.as_ref())?,
                    SpxDomain::None => unreachable!(),
                };
                img.add_manifest_extension(ManifestExtEntry::new_spx_signature_entry(
                    &payload_spx_sig,
                )?)?;

                // Full ECDSA + SPX chain verification MUST succeed.
                img.verify_delegation_chain(true, true, Some(&root_spx_pk), false)?;

                // Verify issuer_key_id == root_ec.x[0] ^ root_spx.data[0].
                let (_, dlgc) = img.get_delegation_chain()?.unwrap();
                let expected_root_id = root_raw_pk.key_id()?
                    ^ u32::from_le_bytes(root_spx_pk.as_bytes()[0..4].try_into().unwrap());
                assert_eq!(dlgc.certs[0].issuer_key_id, expected_root_id);

                // Round-trip extract_extension_params decodes both DLGC and DLGS cleanly.
                let reloaded = Image::from_buffer(img.bytes())?;
                let subs = reloaded.subimages()?;
                let extracted = subs[0].extract_extension_params()?;
                assert!(extracted
                    .iter()
                    .any(|e| matches!(e, ManifestExtEntrySpec::DelegationChain { certs, .. } if certs.len() == depth)));
                assert!(extracted
                    .iter()
                    .any(|e| matches!(e, ManifestExtEntrySpec::DelegationChainSpx { entries, .. } if entries.len() == depth)));

                // Tampering delegate_spx_key in DLGS MUST invalidate ECDSA issuer_signature
                // (proving detached preimage binding of PQ key into ECDSA signature!).
                let mut tampered_spx_key = Image::from_buffer(img.bytes())?;
                let (dlgs_ofs, _) = tampered_spx_key.get_delegation_chain_spx()?.unwrap();
                tampered_spx_key.data.bytes[dlgs_ofs + 12] ^= 0x01;
                assert!(
                    tampered_spx_key
                        .verify_delegation_chain(true, false, Some(&root_spx_pk), false)
                        .is_err(),
                    "Tampering delegate_spx_key must invalidate ECDSA signature!"
                );
            }
        }

        Ok(())
    }
}
