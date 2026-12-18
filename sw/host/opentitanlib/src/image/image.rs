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
use sphincsplus::{SphincsPlus, SpxDomain, SpxPublicKey};
use thiserror::Error;
use zerocopy::FromBytes;

use crate::crypto::ecdsa::{EcdsaPublicKey, EcdsaRawPublicKey, EcdsaRawSignature};
use crate::crypto::mldsa::mldsa_verify;
use crate::crypto::sha256::Sha256Digest;
use crate::crypto::sha384::Sha384Digest;
use crate::image::manifest::{
    CHIP_MANIFEST_VERSION_MAJOR2, CHIP_ROM_EXT_IDENTIFIER, CHIP_ROM_EXT_SIZE_MAX,
    MANIFEST_EXT_ID_MLDSA87_KEY, MANIFEST_EXT_ID_MLDSA87_SIGNATURE, MANIFEST_EXT_ID_SPX_KEY,
    MANIFEST_EXT_ID_SPX_SIGNATURE, MLDSA87_IMAGE_CONTEXT, MLDSA87_PUBLIC_KEY_BYTES,
    MLDSA87_SIGNATURE_BYTES, Manifest, ManifestExtHeader, ManifestKind, SigverifyMldsa87Signature,
    SigverifySpxSignature,
};
use crate::image::manifest_def::{ManifestSigverifyBuffer, ManifestSpec};
use crate::image::manifest_ext::{ManifestExtEntry, ManifestExtEntrySpec};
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
    #[error("Non-zero ML-DSA-87 signature padding byte: 0x{0:02x}.")]
    BadMldsa87SignaturePadding(u8),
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
    padding: u8,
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
                SpxDomain::PreHashedSha384 => {
                    ensure!(
                        !self.spx_hash_reversal_bug,
                        "SPX hash reversal bug is not supported for PreHashedSha384"
                    );
                    Cow::from(Sha384Digest::hash(b).to_vec())
                }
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
        ensure!(
            mldsa.padding == 0,
            ImageError::BadMldsa87SignaturePadding(mldsa.padding)
        );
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
            log::warn!("ROM_EXT is larger than 128k. Link offsets may need recalculating.");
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
            ext_data(
                MANIFEST_EXT_ID_MLDSA87_SIGNATURE,
                size_of::<SigverifyMldsa87Signature>(),
            )?,
        ) {
            (Some(key), Some(signature)) => Ok(Some(Mldsa87SignatureParams {
                key: VerifyingKey::decode(&key.try_into()?),
                signature: signature[..MLDSA87_SIGNATURE_BYTES].try_into()?,
                padding: signature[MLDSA87_SIGNATURE_BYTES],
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

        // Update the offset in the extension table.
        let ext_table_entry = ext_table
            .iter_mut()
            .find(|e| e.identifier == entry_id)
            .ok_or(ImageError::NoExtensionTableEntry(entry_id))?;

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

    /// Compute the SHA384 digest for the signed portion of the `Image`.
    pub fn compute_sha384_digest(&self) -> Result<Sha384Digest> {
        self.map_signed_region(|v| Sha384Digest::hash(v))
    }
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

    /// Compute the SHA384 digest for the signed portion of the `Image`.
    pub fn compute_sha384_digest(&self) -> Result<Sha384Digest> {
        self.map_signed_region(|v| Sha384Digest::hash(v))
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

    #[test]
    fn test_mldsa87_signature_padding_check() -> Result<()> {
        let mut image = Image::read_from_file(&testdata("image/test_image.bin"))?;
        let key_bytes = [0u8; MLDSA87_PUBLIC_KEY_BYTES];
        let key = VerifyingKey::<MlDsa87>::decode(&key_bytes.into());
        let sig_bytes = [0u8; MLDSA87_SIGNATURE_BYTES];

        // Register extension table entries for ML-DSA-87 key and signature.
        {
            let manifest = image.borrow_manifest_mut()?;
            manifest.extensions.entries[0].identifier = MANIFEST_EXT_ID_MLDSA87_KEY;
            manifest.extensions.entries[0].offset = 0;
            manifest.extensions.entries[1].identifier = MANIFEST_EXT_ID_MLDSA87_SIGNATURE;
            manifest.extensions.entries[1].offset = 0;
        }
        image.add_manifest_extension(ManifestExtEntry::new_mldsa87_key_entry(&key)?)?;
        image.add_manifest_extension(ManifestExtEntry::new_mldsa87_signature_entry(&sig_bytes)?)?;

        assert!(image.get_mldsa87_signature()?.is_some());

        // Corrupt padding byte 4627: parsing must still succeed (so ECDSA/SPX-only
        // verification is unaffected), while ML-DSA-87 verification must reject it.
        let sig_ofs = image
            .borrow_manifest()?
            .extensions
            .entries
            .iter()
            .find(|e| e.identifier == MANIFEST_EXT_ID_MLDSA87_SIGNATURE)
            .unwrap()
            .offset as usize;
        image.data.bytes[sig_ofs + size_of::<ManifestExtHeader>() + MLDSA87_SIGNATURE_BYTES] = 0x5a;
        let params = image.get_sigverify_params_from_manifest()?;
        let err = params.mldsa87_verify(&[]).err().unwrap();
        assert!(
            matches!(
                err.downcast_ref::<ImageError>(),
                Some(ImageError::BadMldsa87SignaturePadding(0x5a))
            ),
            "unexpected error: {err:?}"
        );
        Ok(())
    }

    #[test]
    fn test_spx_verify_prehashed_sha384() -> Result<()> {
        use sphincsplus::SpxSecretKey;

        let mut image = Image::read_from_file(&testdata("image/test_image.bin"))?;
        let (sk, pk) = SpxSecretKey::new_keypair(SphincsPlus::Sha2128sSimple)?;

        {
            let manifest = image.borrow_manifest_mut()?;
            manifest.extensions.entries[0].identifier = MANIFEST_EXT_ID_SPX_KEY;
            manifest.extensions.entries[0].offset = 0;
            manifest.extensions.entries[1].identifier = MANIFEST_EXT_ID_SPX_SIGNATURE;
            manifest.extensions.entries[1].offset = 0;
        }
        image.add_manifest_extension(ManifestExtEntry::new_spx_key_entry(&pk)?)?;
        image.allocate_manifest_extension(
            MANIFEST_EXT_ID_SPX_SIGNATURE,
            size_of::<crate::image::manifest::ManifestExtSpxSignature>(),
        )?;
        image.update_length()?;
        let signed_ids = HashSet::from([MANIFEST_EXT_ID_SPX_KEY]);
        image.update_signed_region(&signed_ids)?;

        let digest = image.compute_sha384_digest()?;
        let sig = sk.sign(SpxDomain::PreHashedSha384, digest.as_ref())?;
        image.add_manifest_extension(ManifestExtEntry::new_spx_signature_entry(&sig)?)?;

        let params = image.get_sigverify_params_from_manifest()?;
        image.map_signed_region(|b| params.spx_verify(b, SpxDomain::PreHashedSha384))??;

        let reversed_params = image
            .get_sigverify_params_from_manifest()?
            .with_hash_reversal_bug(true);
        assert!(
            image
                .map_signed_region(|b| reversed_params.spx_verify(b, SpxDomain::PreHashedSha384))?
                .is_err()
        );
        Ok(())
    }
}
