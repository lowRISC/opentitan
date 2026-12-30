// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

use anyhow::{Context, Result, bail, ensure};
use clap::{Args, Subcommand};
use serde_annotate::Annotate;
use std::any::Any;
use std::collections::HashSet;
use std::convert::TryInto;
use std::fs::File;
use std::io::Write;
use std::path::{Path, PathBuf};

use ml_dsa::{MlDsa87, SigningKey};
use opentitanlib::app::TransportWrapper;
use opentitanlib::app::command::CommandDispatch;

use opentitanlib::crypto::ecdsa::{
    EcdsaPrivateKey, EcdsaPublicKey, EcdsaRawPublicKey, EcdsaRawSignature,
};
use opentitanlib::crypto::mldsa::{load_mldsa_key, mldsa_sign};
use opentitanlib::crypto::sha256::Sha256Digest;
use opentitanlib::crypto::sha384::Sha384Digest;
use opentitanlib::image::image::{self, ImageAssembler};
use opentitanlib::image::manifest::{
    MLDSA87_IMAGE_CONTEXT, ManifestExtMldsa87Signature, ManifestExtSpxSignature, ManifestKind,
};
use opentitanlib::image::manifest_def::ManifestSpec;
use opentitanlib::image::manifest_ext::{ManifestExtEntry, ManifestExtId};
use opentitanlib::util::file::{FromReader, ToWriter};
use opentitanlib::util::parse_int::ParseInt;
use sphincsplus::{
    DecodeKey, SphincsPlus, SpxDomain, SpxError, SpxPublicKey, SpxRawSignature, SpxSecretKey,
};

/// Bootstrap the target device.
#[derive(Debug, Args)]
pub struct AssembleCommand {
    /// The size of the image to assemble.
    // TODO: hardcoded to RRAM's 2 MiB data-partition size for now; this
    // should be threaded through per-top instead of defaulted, since
    // flash-based tops (e.g. englishbreakfast) only have 1 MiB.
    #[arg(short, long, value_parser = usize::from_str, default_value="2097152")]
    size: usize,
    /// Whether or not the assembled image is mirrored.
    #[arg(short, long, action = clap::ArgAction::Set, default_value = "true")]
    mirror: bool,
    /// Filename to write the assembled image to.
    #[arg(short, long)]
    output: PathBuf,
    /// One or more filename@offset specifiers to assemble into an image.
    #[arg(value_name = "FILE", required = true, num_args = 0..)]
    filename: Vec<String>,
}

impl CommandDispatch for AssembleCommand {
    fn run(
        &self,
        _context: &dyn Any,
        _transport: &TransportWrapper,
    ) -> Result<Option<Box<dyn erased_serde::Serialize>>> {
        let mut image = ImageAssembler::with_params(self.size, self.mirror);
        // Filter out empty arguments that could appear e.g. because of bazel
        // and also trim extra spaces if necessary.
        let filenames = self
            .filename
            .iter()
            .map(|x| x.trim())
            .filter(|x| !x.is_empty())
            .collect::<Vec<_>>();
        if filenames.is_empty() {
            log::warn!("No filenames provided, will produce an empty image")
        }
        image.parse(&filenames)?;
        let content = image.assemble()?;
        std::fs::write(&self.output, content)?;
        Ok(None)
    }
}

/// Manifest show command.
#[derive(Debug, Args)]
pub struct ManifestShowCommand {
    /// Filename for the image to display.
    image: PathBuf,
}

#[derive(Debug, Annotate)]
pub struct ManifestShowResult {
    #[annotate(format=hex)]
    kind: ManifestKind,
    #[annotate(format=hex)]
    offset: usize,
    manifest: ManifestSpec,
}

impl CommandDispatch for ManifestShowCommand {
    fn run(
        &self,
        _context: &dyn Any,
        _transport: &TransportWrapper,
    ) -> Result<Option<Box<dyn erased_serde::Serialize>>> {
        let image = image::Image::read_from_file(&self.image)?;
        let result = image
            .subimages()?
            .iter()
            .map(|s| ManifestShowResult {
                kind: s.kind,
                offset: s.offset,
                manifest: s.manifest.try_into().expect("manifest conversion"),
            })
            .collect::<Vec<_>>();
        Ok(Some(Box::new(result)))
    }
}

/// Manifest update command.
#[derive(Debug, Args)]
pub struct ManifestUpdateCommand {
    /// Filename for the image to update.
    image: PathBuf,
    /// Filename for an HJSON configuration specifying manifest fields.
    #[arg(short, long)]
    manifest: Option<PathBuf>,
    /// Update the length field of the manifest automatically.
    #[arg(long, action = clap::ArgAction::Set, default_value = "true")]
    update_length: bool,
    /// Filename for an external ECDSA signature file.
    #[arg(long)]
    ecdsa_signature: Option<PathBuf>,
    /// Filename for an external SPHINCS+ signature file.
    #[arg(short, long)]
    spx_signature: Option<PathBuf>,
    /// Filename for an external ML-DSA-87 signature file.
    ///
    /// The signature is over the signed region of the image (see `image message`)
    /// with an empty context string (pure mode).
    #[arg(long)]
    mldsa_signature: Option<PathBuf>,
    /// Filename for the ECDSA key corresponding to the signature.
    ///
    /// Passing a private key indicates the key will be used for signing.
    #[arg(long)]
    ecdsa_key: Option<PathBuf>,
    /// Filename for the SPHINCS+ key corresponding to the signature.
    ///
    /// Passing a private key indicates the key will be used for signing.
    #[arg(long)]
    spx_key: Option<PathBuf>,
    /// Filename for the ML-DSA-87 key corresponding to the signature.
    ///
    /// Passing a private key indicates the key will be used for signing.
    #[arg(long)]
    mldsa_key: Option<PathBuf>,
    /// The signature domain (None, Pure, PreHashedSha256, PreHashedSha384)
    #[arg(long, default_value_t = SpxDomain::default())]
    domain: SpxDomain,
    /// The signature algorithm (Shake128sSimple, Sha2128sSimple)
    #[arg(long, default_value_t = SphincsPlus::Sha2128sSimple)]
    spx_algorithm: SphincsPlus,
    /// Set to true if the firmware uses a byte-reversed representation of the hash.
    #[arg(long, action = clap::ArgAction::Set, default_value = "false")]
    spx_hash_reversal_bug: bool,
    /// Filename to write the output to instead of updating the input file.
    #[arg(short, long)]
    output: Option<PathBuf>,
    /// Sign the image when private keys are are given.
    #[arg(long, action = clap::ArgAction::Set, default_value = "true")]
    private_keys_sign: bool,
}

fn load_ecdsa_key(key_file: &Path) -> Result<(EcdsaPublicKey, Option<EcdsaPrivateKey>)> {
    match EcdsaPublicKey::load(key_file) {
        Ok(key) => Ok((key, None)),
        Err(_) => match EcdsaPrivateKey::load(key_file) {
            Ok(key) => Ok((key.public_key(), Some(key))),
            Err(e) => Err(e),
        },
    }
}

/// Allocates space for the signature extension `id` unless it is already present.
fn allocate_signature_extension(
    image: &mut image::Image,
    id: ManifestExtId,
    size: usize,
) -> Result<()> {
    let id = u32::from(id);
    if !image
        .borrow_manifest()?
        .extensions
        .entries
        .iter()
        .any(|e| e.identifier == id && e.offset != 0)
    {
        image.allocate_manifest_extension(id, size)?;
    }
    Ok(())
}

impl CommandDispatch for ManifestUpdateCommand {
    fn run(
        &self,
        _context: &dyn Any,
        _transport: &TransportWrapper,
    ) -> Result<Option<Box<dyn erased_serde::Serialize>>> {
        let mut image = image::Image::read_from_file(&self.image)?;
        let mut update_length = self.update_length;

        // Some sanity check
        image
            .manifest_sanity_check()
            .context("Image doesn't appear to contain a manifest, or the manifest is corrupted")?;
        // Load the manifest HJSON definition and update the image.
        let manifest = self
            .manifest
            .as_deref()
            .map(ManifestSpec::read_from_file)
            .unwrap_or(Ok(Default::default()))?;
        let ext = manifest.extension_params.clone();

        update_length = !manifest.has_length() && update_length;
        image.overwrite_manifest(manifest)?;

        // Update image with signed manifest extensions.
        image.add_signed_manifest_extensions(&ext)?;

        // Update the manifest fields that are in the signed region.
        // Load / write ECDSA public key.
        let mut ecdsa_private_key: Option<EcdsaPrivateKey> = None;
        if let Some(key) = &self.ecdsa_key {
            let (public, private) = load_ecdsa_key(key)?;
            image.update_ecdsa_public_key(EcdsaRawPublicKey::try_from(&public)?)?;
            if let Some(private) = private {
                ecdsa_private_key = Some(private);
            }
        }

        // Load / write SPX+ public key.
        let mut spx_private_key: Option<SpxSecretKey> = None;
        if let Some(key) = &self.spx_key {
            let (pk, sk) = match SpxSecretKey::read_pem_file(key.clone()) {
                Ok(sk) => (SpxPublicKey::from(&sk), Some(sk)),
                Err(SpxError::Io(_)) => {
                    // Return error if file could not be read.
                    bail!(std::io::Error::new(
                        std::io::ErrorKind::NotFound,
                        format!("{} not found", key.display())
                    ));
                }
                // Maybe it is a public key, try reading it as such.
                _ => (SpxPublicKey::read_pem_file(key)?, None),
            };

            let key_ext = ManifestExtEntry::new_spx_key_entry(&pk)?;
            image.add_manifest_extension(key_ext)?;
            spx_private_key = sk;
        }

        // Load / write the ML-DSA-87 public key.
        let mut mldsa_private_key: Option<SigningKey<MlDsa87>> = None;
        if let Some(key) = &self.mldsa_key {
            let (pk, sk) = load_mldsa_key::<MlDsa87>(key)?;
            image.add_manifest_extension(ManifestExtEntry::new_mldsa87_key_entry(&pk)?)?;
            mldsa_private_key = sk;
        }

        // Allocate space for the signatures (this impacts the manifest `length`
        // field which is in the signed region of the image). Adding this
        // facilitates offline signing.
        if self.spx_key.is_some() {
            allocate_signature_extension(
                &mut image,
                ManifestExtId::spx_signature,
                std::mem::size_of::<ManifestExtSpxSignature>(),
            )?;
        }
        if self.mldsa_key.is_some() {
            allocate_signature_extension(
                &mut image,
                ManifestExtId::mldsa87_signature,
                std::mem::size_of::<ManifestExtMldsa87Signature>(),
            )?;
        }

        // Update the manifest fields that are in the unsigned region.
        // These extensions will come after `signed_region_end`.
        image.add_unsigned_manifest_extensions(&ext)?;

        // Update manifest `length` field.
        // This is done by default, and will only be skipped if the `length` field is specified in
        // the manifest HJSON, typically during negative tests.
        if update_length {
            image.update_length()?;
        }

        // List out all signed extensions and set the bounds of the signed region.
        let signed_ids = ext
            .iter()
            .filter(|entry_spec| entry_spec.is_signed())
            .map(|e| e.id())
            .chain(vec![
                ManifestExtId::spx_key.into(),
                ManifestExtId::mldsa87_key.into(),
                ManifestExtId::secver_write.into(),
                ManifestExtId::isfb.into(),
                ManifestExtId::isfb_erase.into(),
                ManifestExtId::image_type.into(),
            ])
            .collect::<HashSet<u32>>();
        image.update_signed_region(&signed_ids)?;

        // Remove any unused extensions in the table that do not reference extension data.
        image.drop_null_extensions()?;

        // This private_keys_sign guard is intended to sign the image.
        // There are cases in which we need to not always sign the image.
        if self.private_keys_sign {
            // Online signing takes place if private keys are provided.
            // Sign with ECDSA.
            if let Some(key) = ecdsa_private_key {
                image.update_ecdsa_signature(key.sign(&image.compute_digest()?)?)?;
            }
            // Sign with SPX+.
            if let Some(key) = spx_private_key {
                let sig_bytes = match self.domain {
                    SpxDomain::None | SpxDomain::Pure => {
                        image.map_signed_region(|buf| key.sign(self.domain, buf))??
                    }
                    SpxDomain::PreHashedSha256 => {
                        let digest = image.compute_digest()?;
                        let digest = if self.spx_hash_reversal_bug {
                            digest.to_vec_rev()
                        } else {
                            digest.to_vec()
                        };
                        key.sign(self.domain, &digest)?
                    }
                    SpxDomain::PreHashedSha384 => {
                        ensure!(
                            !self.spx_hash_reversal_bug,
                            "SPX hash reversal bug is not supported for PreHashedSha384"
                        );
                        let digest = image.compute_sha384_digest()?;
                        key.sign(self.domain, digest.as_ref())?
                    }
                };
                image.add_manifest_extension(ManifestExtEntry::new_spx_signature_entry(
                    &sig_bytes,
                )?)?;
            }
            // Sign with ML-DSA-87 (pure mode).
            if let Some(key) = mldsa_private_key {
                let sig_bytes = image
                    .map_signed_region(|buf| mldsa_sign(&key, MLDSA87_IMAGE_CONTEXT, buf))??;
                image.add_manifest_extension(ManifestExtEntry::new_mldsa87_signature_entry(
                    &sig_bytes.encode(),
                )?)?;
            }
        }

        // Offline signing takes place if signatures are provided.
        // Attach ECDSA signature.
        if let Some(ecdsa_signature) = &self.ecdsa_signature {
            let signature = EcdsaRawSignature::read_from_file(ecdsa_signature)?;
            image.update_ecdsa_signature(signature)?;
        }
        // Attach SPX+ signature.
        if let Some(spx_signature) = &self.spx_signature {
            let signature = SpxRawSignature::read_from_file(spx_signature, self.spx_algorithm)?;
            image.add_manifest_extension(ManifestExtEntry::new_spx_signature_entry(
                signature.as_bytes(),
            )?)?;
        }

        // Attach ML-DSA-87 signature.
        if let Some(mldsa_signature) = &self.mldsa_signature {
            let signature = std::fs::read(mldsa_signature)?;
            image.add_manifest_extension(ManifestExtEntry::new_mldsa87_signature_entry(
                &signature,
            )?)?;
        }

        image.write_to_file(self.output.as_ref().unwrap_or(&self.image))?;
        Ok(None)
    }
}

/// Manifest verify command.
#[derive(Debug, Args)]
pub struct ManifestVerifyCommand {
    /// Filename for the image to verify.
    image: PathBuf,
    /// Run verification for ECDSA.
    #[arg(long, action = clap::ArgAction::Set, default_value = "true")]
    ecdsa: bool,
    /// Run verification for SPHINCS+.
    #[arg(short, long)]
    spx: bool,
    /// The SPX signature domain (None, Pure, PreHashedSha256, PreHashedSha384)
    #[arg(long, default_value_t = SpxDomain::default())]
    domain: SpxDomain,
    /// The SPX signature was created with a reversed hash.
    #[arg(long, default_value_t = false)]
    spx_hash_reversal_bug: bool,
    /// Run verification for ML-DSA-87.
    #[arg(long)]
    mldsa: bool,
}

impl CommandDispatch for ManifestVerifyCommand {
    fn run(
        &self,
        _context: &dyn Any,
        _transport: &TransportWrapper,
    ) -> Result<Option<Box<dyn erased_serde::Serialize>>> {
        // Do not silently skip all verification.
        ensure!(
            self.ecdsa || self.spx || self.mldsa,
            "No signature to verify: --ecdsa=false requires --spx or --mldsa"
        );
        let image = image::Image::read_from_file(&self.image)?;
        let digest = image.compute_digest()?;

        // Verify signature.
        let sigverify_params = image
            .get_sigverify_params_from_manifest()?
            .with_hash_reversal_bug(self.spx_hash_reversal_bug);
        if self.ecdsa {
            sigverify_params.verify(&digest)?;
        }

        if self.spx {
            image.map_signed_region(|b| {
                sigverify_params
                    .spx_verify(b, self.domain)
                    .inspect_err(|_| {
                        eprintln!(
                            "SPX+ signature verification for domain '{}' failed",
                            self.domain
                        );
                    })
            })??;
        }

        if self.mldsa {
            image.map_signed_region(|b| {
                sigverify_params
                    .mldsa87_verify(b)
                    .inspect_err(|_| eprintln!("ML-DSA-87 signature verification failed"))
            })??;
        }

        Ok(None)
    }
}

/// Compute digest command.
#[derive(Debug, Args)]
pub struct DigestCommand {
    /// Filename for the image to calculate the digest for.
    image: PathBuf,
    /// Filename for an output bin file.
    #[arg(short, long)]
    bin: Option<PathBuf>,
    /// Compute a SHA-384 digest instead of SHA-256.
    #[arg(long)]
    sha384: bool,
}

/// Response format for the digest command.
#[derive(Annotate)]
pub struct DigestResponse {
    #[annotate(comment = "SHA256 Digest excluding the image signature bytes", format = hexstr)]
    pub digest: Sha256Digest,
}

/// Response format for the SHA-384 digest command.
#[derive(Annotate)]
pub struct Sha384DigestResponse {
    #[annotate(comment = "SHA384 Digest excluding the image signature bytes", format = hexstr)]
    pub digest: Sha384Digest,
}

impl CommandDispatch for DigestCommand {
    fn run(
        &self,
        _context: &dyn Any,
        _transport: &TransportWrapper,
    ) -> Result<Option<Box<dyn erased_serde::Serialize>>> {
        let image = image::Image::read_from_file(&self.image)?;
        if self.sha384 {
            let digest = image.compute_sha384_digest()?;
            if let Some(bin) = &self.bin {
                let mut file = File::create(bin)?;
                file.write_all(digest.as_ref())?;
            }
            return Ok(Some(Box::new(Sha384DigestResponse { digest })));
        }
        let digest = image.compute_digest()?;
        if let Some(bin) = &self.bin {
            let mut file = File::create(bin)?;
            file.write_all(digest.as_ref())?;
        }
        Ok(Some(Box::new(DigestResponse { digest })))
    }
}

/// Extract the signed region of the image, i.e. the message signed in pure
/// mode.
#[derive(Debug, Args)]
pub struct MessageCommand {
    /// Filename for the image to calculate the digest for.
    image: PathBuf,
    /// Filename for an output bin file.
    #[arg(short, long)]
    output: PathBuf,
}

impl CommandDispatch for MessageCommand {
    fn run(
        &self,
        _context: &dyn Any,
        _transport: &TransportWrapper,
    ) -> Result<Option<Box<dyn erased_serde::Serialize>>> {
        let image = image::Image::read_from_file(&self.image)?;
        let mut output = File::create(&self.output)?;
        // Note: the closure returns a Result R, and map_signed region
        // returns Result<R>.  Therefore, double `?` to unwrap both.
        image.map_signed_region(|buf| output.write_all(buf))??;
        Ok(None)
    }
}

#[derive(Debug, Subcommand, CommandDispatch)]
#[allow(clippy::large_enum_variant)]
/// Manifest manipulation commands.
pub enum ManifestCommand {
    Show(ManifestShowCommand),
    Update(ManifestUpdateCommand),
    Verify(ManifestVerifyCommand),
}

#[derive(Debug, Subcommand, CommandDispatch)]
/// Image manipulation commands.
pub enum Image {
    Assemble(AssembleCommand),
    #[command(subcommand)]
    Manifest(ManifestCommand),
    Digest(DigestCommand),
    #[command(alias = "spx-message")]
    Message(MessageCommand),
}
