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
use opentitanlib::image::image::{self, ImageAssembler};
use opentitanlib::image::manifest::{
    MLDSA87_IMAGE_CONTEXT, ManifestExtMldsa87Signature, ManifestExtSpxSignature, ManifestKind,
};
use opentitanlib::image::manifest_def::ManifestSpec;
use opentitanlib::image::manifest_ext::{
    ManifestExtEntry, ManifestExtEntrySpec, ManifestExtId, delegation_cert_alg_spx_domain,
    is_ecdsa_signature_zero, is_spx_signature_zero, validate_delegation_chain,
    validate_manifest_selector_bits,
};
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

impl ManifestShowCommand {
    pub fn execute(&self) -> Result<Vec<ManifestShowResult>> {
        let image = image::Image::read_from_file(&self.image)?;
        let result = image
            .subimages()?
            .iter()
            .map(|s| {
                let mut manifest: ManifestSpec =
                    s.manifest.try_into().expect("manifest conversion");
                manifest.extension_params = s.extract_extension_params().unwrap_or_default();
                ManifestShowResult {
                    kind: s.kind,
                    offset: s.offset,
                    manifest,
                }
            })
            .collect::<Vec<_>>();
        Ok(result)
    }
}

impl CommandDispatch for ManifestShowCommand {
    fn run(
        &self,
        _context: &dyn Any,
        _transport: &TransportWrapper,
    ) -> Result<Option<Box<dyn erased_serde::Serialize>>> {
        Ok(Some(Box::new(self.execute()?)))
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
    /// Filename for the ECDSA key corresponding to the payload signature.
    ///
    /// On delegated images (`DLGC` present), this is the Leaf ECDSA key (used to sign the payload
    /// and verified against `certs[last].delegate_public_key`) and does NOT overwrite
    /// `manifest.ecdsa_public_key` (which holds the Tier-0 Root ECDSA public key).
    #[arg(long)]
    ecdsa_key: Option<PathBuf>,
    /// Filename for the SPHINCS+ key corresponding to the payload signature.
    ///
    /// On Hybrid SPX delegated images (`DLGC` + `DLGS`), this is the Leaf SPX key (verified
    /// against `dlgs.entries[last].delegate_spx_key`) and is NOT attached into `entries[0]`.
    #[arg(long)]
    spx_key: Option<PathBuf>,
    /// Filename for the ML-DSA-87 key corresponding to the signature.
    ///
    /// Passing a private key indicates the key will be used for signing.
    #[arg(long)]
    mldsa_key: Option<PathBuf>,
    /// Filename for the Tier-0 Root ECDSA public or private key on delegated images.
    ///
    /// Populates `manifest.ecdsa_public_key` with the Root ECDSA public key. If a private key
    /// is given and `--issuer-ecdsa-keys` does not already include Tier 0, signs `certs[0]`.
    #[arg(long)]
    root_ecdsa_key: Option<PathBuf>,
    /// Filename for the Tier-0 Root SPHINCS+ public or private key on Hybrid SPX delegated images.
    #[arg(long)]
    root_spx_key: Option<PathBuf>,
    /// Filenames for ECDSA issuer private keys used to sign delegation certificates
    /// (`[root]` for depth 1; `[root, intermediate]` or `[intermediate]` for depth 2).
    #[arg(long)]
    issuer_ecdsa_keys: Vec<PathBuf>,
    /// Filenames for SPHINCS+ issuer private keys used to sign Hybrid SPX delegation certificates
    /// (`[root]` for depth 1; `[root, intermediate]` or `[intermediate]` for depth 2).
    #[arg(long)]
    issuer_spx_keys: Vec<PathBuf>,
    /// The signature domain (None, Pure, PreHashedSha256)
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

fn load_spx_key(key_file: &Path) -> Result<(SpxPublicKey, Option<SpxSecretKey>)> {
    match SpxSecretKey::read_pem_file(key_file) {
        Ok(sk) => Ok((SpxPublicKey::from(&sk), Some(sk))),
        Err(SpxError::Io(_)) => bail!(std::io::Error::new(
            std::io::ErrorKind::NotFound,
            format!("{} not found", key_file.display())
        )),
        _ => Ok((SpxPublicKey::read_pem_file(key_file)?, None)),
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

#[inline(never)]
fn load_and_attach_mldsa_key(
    image: &mut image::Image,
    key_path: &Path,
) -> Result<Option<Box<SigningKey<MlDsa87>>>> {
    let (pk, sk) = load_mldsa_key::<MlDsa87>(key_path)?;
    image.add_manifest_extension(ManifestExtEntry::new_mldsa87_key_entry(&pk)?)?;
    Ok(sk.map(Box::new))
}

#[inline(never)]
fn sign_and_attach_mldsa_payload(
    image: &mut image::Image,
    key: &SigningKey<MlDsa87>,
) -> Result<()> {
    let sig_bytes =
        image.map_signed_region(|buf| mldsa_sign(key, MLDSA87_IMAGE_CONTEXT, buf))??;
    image.add_manifest_extension(ManifestExtEntry::new_mldsa87_signature_entry(
        &sig_bytes.encode(),
    )?)?;
    Ok(())
}

#[derive(Default)]
struct DelegationKeyHints {
    root_ecdsa: Option<PathBuf>,
    issuer_ecdsa: Vec<PathBuf>,
    root_spx: Option<PathBuf>,
    issuer_spx: Vec<PathBuf>,
}

impl ManifestUpdateCommand {
    #[inline(never)]
    fn sign_delegation_chain_for_update(
        &self,
        image: &mut image::Image,
        delegated_spx_domain: Option<SpxDomain>,
        delegated_root_ecdsa_pub: Option<&EcdsaPublicKey>,
        delegated_root_ecdsa_priv: Option<EcdsaPrivateKey>,
        hints: &DelegationKeyHints,
    ) -> Result<()> {
        let (_, dlgc) = image
            .get_delegation_chain()?
            .context("Missing DLGC delegation chain")?;
        let depth = dlgc.cert_count as usize;
        let effective_issuer_ecdsa = if !self.issuer_ecdsa_keys.is_empty() {
            &self.issuer_ecdsa_keys[..]
        } else {
            &hints.issuer_ecdsa[..]
        };
        let effective_root_spx = self.root_spx_key.as_ref().or(hints.root_spx.as_ref());
        let effective_issuer_spx = if !self.issuer_spx_keys.is_empty() {
            &self.issuer_spx_keys[..]
        } else {
            &hints.issuer_spx[..]
        };

        // Resolve Root SPX public key and per-tier SPX signing keys (if Hybrid SPX).
        let mut root_spx_pub: Option<SpxPublicKey> = None;
        let mut root_spx_priv: Option<SpxSecretKey> = None;
        if let Some(root_spx_path) = effective_root_spx {
            let (pk, sk) = load_spx_key(root_spx_path)?;
            root_spx_pub = Some(pk);
            root_spx_priv = sk;
        } else if effective_issuer_spx.len() == depth {
            let (pk, sk) = load_spx_key(&effective_issuer_spx[0])?;
            root_spx_pub = Some(pk);
            root_spx_priv = sk;
        }

        // Build ECDSA issuer key list per tier (`0..depth`).
        let mut loaded_ecdsa_issuers = Vec::with_capacity(effective_issuer_ecdsa.len());
        for p in effective_issuer_ecdsa {
            loaded_ecdsa_issuers.push(load_ecdsa_key(p)?);
        }
        let ecdsa_tiers: Vec<Option<EcdsaPrivateKey>> = if depth == 1 {
            if loaded_ecdsa_issuers.len() == 1 {
                let (pk, sk) = loaded_ecdsa_issuers.remove(0);
                if let Some(root_pub) = delegated_root_ecdsa_pub {
                    ensure!(
                        EcdsaRawPublicKey::try_from(&pk)? == EcdsaRawPublicKey::try_from(root_pub)?,
                        "issuer_ecdsa_keys[0] does not match --root-ecdsa-key"
                    );
                }
                ensure!(
                    sk.is_some(),
                    "issuer_ecdsa_keys[0] must be a private key to sign certs[0]"
                );
                vec![sk]
            } else if loaded_ecdsa_issuers.is_empty() {
                if is_ecdsa_signature_zero(&dlgc.certs[0].issuer_signature) {
                    vec![delegated_root_ecdsa_priv]
                } else {
                    vec![None]
                }
            } else {
                bail!(
                    "Too many --issuer-ecdsa-keys ({}) for depth-1 delegation chain",
                    loaded_ecdsa_issuers.len()
                );
            }
        } else if loaded_ecdsa_issuers.len() == 2 {
            let (pk0, sk0) = loaded_ecdsa_issuers.remove(0);
            let (_, sk1) = loaded_ecdsa_issuers.remove(0);
            if let Some(root_pub) = delegated_root_ecdsa_pub {
                ensure!(
                    EcdsaRawPublicKey::try_from(&pk0)? == EcdsaRawPublicKey::try_from(root_pub)?,
                    "issuer_ecdsa_keys[0] does not match --root-ecdsa-key"
                );
            }
            ensure!(sk0.is_some(), "issuer_ecdsa_keys[0] must be a private key");
            ensure!(sk1.is_some(), "issuer_ecdsa_keys[1] must be a private key");
            vec![sk0, sk1]
        } else if loaded_ecdsa_issuers.len() == 1 {
            let (_, sk1) = loaded_ecdsa_issuers.remove(0);
            ensure!(sk1.is_some(), "issuer_ecdsa_keys[0] must be a private key");
            if is_ecdsa_signature_zero(&dlgc.certs[0].issuer_signature) {
                ensure!(
                    delegated_root_ecdsa_priv.is_some(),
                    "certs[0] is unsigned: provide a private --root-ecdsa-key or two --issuer-ecdsa-keys"
                );
                vec![delegated_root_ecdsa_priv, sk1]
            } else {
                // Offline Root HSM pre-signed certs[0]; sign only certs[1] online.
                vec![None, sk1]
            }
        } else if loaded_ecdsa_issuers.is_empty() {
            vec![None, None]
        } else {
            bail!(
                "Too many --issuer-ecdsa-keys ({}) for depth-2 delegation chain",
                loaded_ecdsa_issuers.len()
            );
        };

        if ecdsa_tiers.iter().any(|k| k.is_some()) {
            let refs: Vec<Option<&EcdsaPrivateKey>> =
                ecdsa_tiers.iter().map(|k| k.as_ref()).collect();
            image.sign_delegation_chain_ecdsa_tiers(&refs, root_spx_pub.as_ref())?;
        }

        if delegated_spx_domain.is_some() {
            let (_, dlgs) = image
                .get_delegation_chain_spx()?
                .context("Hybrid SPX delegation chain missing DLGS container")?;
            let mut loaded_spx_issuers = Vec::with_capacity(effective_issuer_spx.len());
            for p in effective_issuer_spx {
                loaded_spx_issuers.push(load_spx_key(p)?);
            }
            let spx_tiers: Vec<Option<SpxSecretKey>> = if depth == 1 {
                if loaded_spx_issuers.len() == 1 {
                    let (pk0, sk) = loaded_spx_issuers.remove(0);
                    if let Some(ref root_pk) = root_spx_pub {
                        ensure!(
                            pk0.as_bytes() == root_pk.as_bytes(),
                            "issuer_spx_keys[0] does not match --root-spx-key"
                        );
                    }
                    ensure!(sk.is_some(), "issuer_spx_keys[0] must be a private key");
                    vec![sk]
                } else if loaded_spx_issuers.is_empty() {
                    if is_spx_signature_zero(&dlgs.entries[0].signature) {
                        vec![root_spx_priv]
                    } else {
                        vec![None]
                    }
                } else {
                    bail!(
                        "Too many --issuer-spx-keys ({}) for depth-1 delegation chain",
                        loaded_spx_issuers.len()
                    );
                }
            } else if loaded_spx_issuers.len() == 2 {
                let (pk0, sk0) = loaded_spx_issuers.remove(0);
                let (_, sk1) = loaded_spx_issuers.remove(0);
                if let Some(ref root_pk) = root_spx_pub {
                    ensure!(
                        pk0.as_bytes() == root_pk.as_bytes(),
                        "issuer_spx_keys[0] does not match --root-spx-key"
                    );
                }
                ensure!(sk0.is_some(), "issuer_spx_keys[0] must be a private key");
                ensure!(sk1.is_some(), "issuer_spx_keys[1] must be a private key");
                vec![sk0, sk1]
            } else if loaded_spx_issuers.len() == 1 {
                let (_, sk1) = loaded_spx_issuers.remove(0);
                ensure!(sk1.is_some(), "issuer_spx_keys[0] must be a private key");
                if is_spx_signature_zero(&dlgs.entries[0].signature) {
                    ensure!(
                        root_spx_priv.is_some(),
                        "dlgs.entries[0] is unsigned: provide a private --root-spx-key or two --issuer-spx-keys"
                    );
                    vec![root_spx_priv, sk1]
                } else {
                    vec![None, sk1]
                }
            } else if loaded_spx_issuers.is_empty() {
                vec![None, None]
            } else {
                bail!(
                    "Too many --issuer-spx-keys ({}) for depth-2 delegation chain",
                    loaded_spx_issuers.len()
                );
            };

            if spx_tiers.iter().any(|k| k.is_some()) {
                let refs: Vec<Option<&SpxSecretKey>> =
                    spx_tiers.iter().map(|k| k.as_ref()).collect();
                image.sign_delegation_chain_spx_tiers(&refs)?;
            }

            // Enforce zero unsigned SPX entries remain.
            let (_, final_dlgs) = image.get_delegation_chain_spx()?.unwrap();
            for (t, entry) in final_dlgs.entries.iter().enumerate() {
                ensure!(
                    !is_spx_signature_zero(&entry.signature),
                    "Delegation DLGS entry[{t}] is unsigned (all-zero signature); provide issuer SPX keys or pre-signed signature"
                );
            }
        }

        // Enforce zero unsigned DLGC certificates remain.
        let (_, final_dlgc) = image.get_delegation_chain()?.unwrap();
        validate_delegation_chain(&final_dlgc, /*require_signed=*/ true)?;
        Ok(())
    }

    pub fn execute(&self) -> Result<()> {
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

        // Extract optional delegation signing key hints from HJSON spec (CLI flags take precedence).
        let mut hints = DelegationKeyHints::default();
        for e in &ext {
            match e {
                ManifestExtEntrySpec::DelegationChain {
                    root_ecdsa_key,
                    issuer_ecdsa_keys,
                    ..
                } => {
                    if hints.root_ecdsa.is_none() {
                        hints.root_ecdsa = root_ecdsa_key.clone();
                    }
                    if hints.issuer_ecdsa.is_empty() {
                        hints.issuer_ecdsa = issuer_ecdsa_keys.clone();
                    }
                }
                ManifestExtEntrySpec::DelegationChainSpx {
                    root_spx_key,
                    issuer_spx_keys,
                    ..
                } => {
                    if hints.root_spx.is_none() {
                        hints.root_spx = root_spx_key.clone();
                    }
                    if hints.issuer_spx.is_empty() {
                        hints.issuer_spx = issuer_spx_keys.clone();
                    }
                }
                _ => {}
            }
        }

        update_length = !manifest.has_length() && update_length;
        image.overwrite_manifest(manifest)?;

        // Update image with signed manifest extensions (includes DLGC at tail of signed region).
        image.add_signed_manifest_extensions(&ext)?;

        let is_delegated = image.has_delegation_chain()?;
        let mut ecdsa_private_key: Option<EcdsaPrivateKey> = None;
        let mut spx_private_key: Option<SpxSecretKey> = None;
        let mut mldsa_private_key: Option<Box<SigningKey<MlDsa87>>> = None;
        let mut delegated_leaf_spx_pub: Option<SpxPublicKey> = None;
        let mut delegated_spx_domain: Option<SpxDomain> = None;
        let mut delegated_root_ecdsa_pub: Option<EcdsaPublicKey> = None;
        let mut delegated_root_ecdsa_priv: Option<EcdsaPrivateKey> = None;

        if is_delegated {
            validate_manifest_selector_bits(
                image.borrow_manifest()?.usage_constraints.selector_bits,
            )?;
            let (_, dlgc) = image
                .get_delegation_chain()?
                .context("Missing DLGC delegation chain")?;
            let depth = dlgc.cert_count as usize;
            delegated_spx_domain = delegation_cert_alg_spx_domain(dlgc.certs[0].delegate_key_alg)?;

            // Resolve Tier-0 Root ECDSA key and write it into `manifest.pub_key` (Decision D2, H1).
            let effective_root_ecdsa = self.root_ecdsa_key.as_ref().or(hints.root_ecdsa.as_ref());
            let effective_issuer_ecdsa = if !self.issuer_ecdsa_keys.is_empty() {
                &self.issuer_ecdsa_keys
            } else {
                &hints.issuer_ecdsa
            };
            if let Some(root_path) = effective_root_ecdsa {
                let (root_pub, root_priv) = load_ecdsa_key(root_path)?;
                image.update_ecdsa_public_key(EcdsaRawPublicKey::try_from(&root_pub)?)?;
                delegated_root_ecdsa_pub = Some(root_pub);
                delegated_root_ecdsa_priv = root_priv;
            } else if effective_issuer_ecdsa.len() == depth {
                let (root_pub, root_priv) = load_ecdsa_key(&effective_issuer_ecdsa[0])?;
                image.update_ecdsa_public_key(EcdsaRawPublicKey::try_from(&root_pub)?)?;
                delegated_root_ecdsa_pub = Some(root_pub);
                delegated_root_ecdsa_priv = root_priv;
            }
            // Enforce that manifest.pub_key carries the Tier-0 Root ECDSA public key (catches
            // pre-signed chains missing --root-ecdsa-key while still allowing post_signing_attach
            // where `pre` already has pub_key populated).
            ensure!(
                image
                    .borrow_manifest()?
                    .pub_key
                    .data
                    .iter()
                    .any(|&w| w != 0),
                "Delegated image requires --root-ecdsa-key to populate manifest.pub_key"
            );

            // `--ecdsa-key` on a delegated image is the Leaf signing key: verify it matches
            // `certs[last].delegate_public_key` and do NOT overwrite `manifest.pub_key`!
            if let Some(key) = &self.ecdsa_key {
                let (leaf_pub, leaf_priv) = load_ecdsa_key(key)?;
                let leaf_raw = EcdsaRawPublicKey::try_from(&leaf_pub)?.to_vec()?;
                let cert_leaf_pk: Vec<u8> = dlgc
                    .certs
                    .last()
                    .unwrap()
                    .delegate_public_key
                    .x
                    .iter()
                    .chain(dlgc.certs.last().unwrap().delegate_public_key.y.iter())
                    .flat_map(|w| w.to_le_bytes())
                    .collect();
                ensure!(
                    leaf_raw == cert_leaf_pk,
                    "Delegated --ecdsa-key public key does not match certs[last].delegate_public_key"
                );
                ecdsa_private_key = leaf_priv;
            }

            // `--spx-key` on a Hybrid SPX delegated image is the Leaf SPX key: do NOT attach
            // it into `entries[0]` (H2), only allocate `entries[1]` (`spx_signature`) and verify
            // it against `dlgs.entries[last].delegate_spx_key` once unsigned extensions are added.
            if let Some(key) = &self.spx_key {
                ensure!(
                    delegated_spx_domain.is_some(),
                    "--spx-key provided for an ECDSA-only delegation chain"
                );
                let (pk, sk) = load_spx_key(key)?;
                delegated_leaf_spx_pub = Some(pk);
                spx_private_key = sk;
            }
            if self.mldsa_key.is_some() {
                bail!("ML-DSA-87 delegation is not yet supported");
            }
        } else {
            // Legacy Direct Boot flow (unchanged).
            if let Some(key) = &self.ecdsa_key {
                let (public, private) = load_ecdsa_key(key)?;
                image.update_ecdsa_public_key(EcdsaRawPublicKey::try_from(&public)?)?;
                if let Some(private) = private {
                    ecdsa_private_key = Some(private);
                }
            }

            if let Some(key) = &self.spx_key {
                let (pk, sk) = load_spx_key(key)?;
                let key_ext = ManifestExtEntry::new_spx_key_entry(&pk)?;
                image.add_manifest_extension(key_ext)?;
                spx_private_key = sk;
            }

            if let Some(key) = &self.mldsa_key {
                mldsa_private_key = load_and_attach_mldsa_key(&mut image, key)?;
            }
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

        // Update the manifest fields that are in the unsigned region (includes DLGS in entries[9]).
        // These extensions will come after `signed_region_end`.
        image.add_unsigned_manifest_extensions(&ext)?;

        // Verify Leaf SPX key matches `dlgs.entries[last].delegate_spx_key` on Hybrid SPX chains.
        if let Some(ref leaf_spx_pk) = delegated_leaf_spx_pub {
            let (_, dlgs) = image
                .get_delegation_chain_spx()?
                .context("Hybrid SPX delegation chain requires DLGS companion container")?;
            let cert_leaf_spx: Vec<u8> = dlgs
                .entries
                .last()
                .unwrap()
                .delegate_spx_key
                .data
                .iter()
                .flat_map(|w| w.to_le_bytes())
                .collect();
            ensure!(
                leaf_spx_pk.as_bytes() == cert_leaf_spx.as_slice(),
                "Delegated --spx-key public key does not match dlgs.entries[last].delegate_spx_key"
            );
        }

        // Update manifest `length` field.
        // This is done by default, and will only be skipped if the `length` field is specified in
        // the manifest HJSON, typically during negative tests.
        if update_length {
            image.update_length()?;
        }

        // List out all signed extensions and set the bounds of the signed region.
        // Note: DLGC (`delegation_cert`) IS signed; DLGS (`delegation_cert_spx`) is NOT signed.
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
                ManifestExtId::delegation_cert.into(),
            ])
            .collect::<HashSet<u32>>();
        image.update_signed_region(&signed_ids)?;

        // Remove any unused extensions in the table that do not reference extension data.
        image.drop_null_extensions()?;
        image.check_delegation_extension_slots()?;

        // Sign delegation chain (DLGC + optional DLGS) BEFORE computing payload digest, because
        // DLGC resides inside `signed_region_end`!
        if is_delegated {
            self.sign_delegation_chain_for_update(
                &mut image,
                delegated_spx_domain,
                delegated_root_ecdsa_pub.as_ref(),
                delegated_root_ecdsa_priv,
                &hints,
            )?;
        }

        // This private_keys_sign guard is intended to sign the image.
        // There are cases in which we need to not always sign the image.
        if self.private_keys_sign {
            // Online signing takes place if private keys are provided.
            // Sign with ECDSA (Root key in direct boot; Leaf key in delegated boot).
            if let Some(key) = ecdsa_private_key {
                image.update_ecdsa_signature(key.sign(&image.compute_digest()?)?)?;
            }
            // Sign with SPX+.
            if let Some(key) = spx_private_key {
                let effective_domain = match delegated_spx_domain {
                    Some(cert_dom) => {
                        if self.domain != SpxDomain::None {
                            ensure!(
                                self.domain == cert_dom,
                                "--domain ({}) conflicts with delegation cert algorithm domain ({})",
                                self.domain,
                                cert_dom
                            );
                        }
                        cert_dom
                    }
                    None => self.domain,
                };
                let sig_bytes = match effective_domain {
                    SpxDomain::None | SpxDomain::Pure => {
                        image.map_signed_region(|buf| key.sign(effective_domain, buf))??
                    }
                    SpxDomain::PreHashedSha256 => {
                        let digest = image.compute_digest()?;
                        let digest = if self.spx_hash_reversal_bug {
                            digest.to_vec_rev()
                        } else {
                            digest.to_vec()
                        };
                        key.sign(effective_domain, &digest)?
                    }
                };
                image.add_manifest_extension(ManifestExtEntry::new_spx_signature_entry(
                    &sig_bytes,
                )?)?;
            }
            // Sign with ML-DSA-87 (pure mode).
            if let Some(key) = mldsa_private_key {
                sign_and_attach_mldsa_payload(&mut image, &key)?;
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
        Ok(())
    }
}

impl CommandDispatch for ManifestUpdateCommand {
    fn run(
        &self,
        _context: &dyn Any,
        _transport: &TransportWrapper,
    ) -> Result<Option<Box<dyn erased_serde::Serialize>>> {
        self.execute()?;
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
    /// Filename for the Tier-0 Root SPHINCS+ public key (required when verifying Hybrid SPX
    /// delegated images with `--spx`).
    #[arg(long)]
    root_spx_key: Option<PathBuf>,
    /// The SPX signature domain (None, Pure, PreHashedSha256)
    #[arg(long, default_value_t = SpxDomain::default())]
    domain: SpxDomain,
    /// The SPX signature was created with a reversed hash.
    #[arg(long, default_value_t = false)]
    spx_hash_reversal_bug: bool,
    /// Run verification for ML-DSA-87.
    #[arg(long)]
    mldsa: bool,
}

impl ManifestVerifyCommand {
    pub fn execute(&self) -> Result<()> {
        // Do not silently skip all verification.
        ensure!(
            self.ecdsa || self.spx || self.mldsa,
            "No signature to verify: --ecdsa=false requires --spx or --mldsa"
        );
        let image = image::Image::read_from_file(&self.image)?;
        image.check_delegation_extension_slots()?;

        if image.has_delegation_chain()? {
            ensure!(
                !self.mldsa,
                "ML-DSA-87 delegation verification is not yet supported"
            );
            let root_spx_pub = self
                .root_spx_key
                .as_deref()
                .map(SpxPublicKey::read_pem_file)
                .transpose()?;
            image.verify_delegation_chain(
                self.ecdsa,
                self.spx,
                root_spx_pub.as_ref(),
                self.spx_hash_reversal_bug,
            )?;
            return Ok(());
        }

        ensure!(
            image.get_delegation_chain_spx()?.is_none(),
            "Orphaned DLGS extension in entries[9] without DLGC in entries[8]"
        );

        let digest = image.compute_digest()?;

        // Verify signature (Direct Boot).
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

        Ok(())
    }
}

impl CommandDispatch for ManifestVerifyCommand {
    fn run(
        &self,
        _context: &dyn Any,
        _transport: &TransportWrapper,
    ) -> Result<Option<Box<dyn erased_serde::Serialize>>> {
        self.execute()?;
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
}

/// Response format for the digest command.
#[derive(Annotate)]
pub struct DigestResponse {
    #[annotate(comment = "SHA256 Digest excluding the image signature bytes", format = hexstr)]
    pub digest: Sha256Digest,
}

impl CommandDispatch for DigestCommand {
    fn run(
        &self,
        _context: &dyn Any,
        _transport: &TransportWrapper,
    ) -> Result<Option<Box<dyn erased_serde::Serialize>>> {
        let image = image::Image::read_from_file(&self.image)?;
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
#[allow(clippy::large_enum_variant)]
/// Image manipulation commands.
pub enum Image {
    Assemble(AssembleCommand),
    #[command(subcommand)]
    Manifest(ManifestCommand),
    Digest(DigestCommand),
    #[command(alias = "spx-message")]
    Message(MessageCommand),
}

#[cfg(test)]
mod tests {
    use super::*;
    use opentitanlib::image::manifest::{
        CHIP_BL0_IDENTIFIER, CHIP_MANIFEST_VERSION_MAJOR2, CHIP_MANIFEST_VERSION_MINOR1,
        MANIFEST_EXT_ID_DELEGATION_CERT, MANIFEST_EXT_ID_DELEGATION_CERT_SPX,
        MANIFEST_EXT_TABLE_ENTRY_DELEGATION_CHAIN, MANIFEST_EXT_TABLE_ENTRY_DELEGATION_CHAIN_PQ,
    };
    use sphincsplus::EncodeKey;

    fn test_temp_dir(name: &str) -> Result<PathBuf> {
        let base = std::env::var_os("TEST_TMPDIR")
            .map(PathBuf::from)
            .unwrap_or_else(std::env::temp_dir);
        let dir = base.join(format!("ot_dlg_test_{name}_{}", std::process::id()));
        std::fs::create_dir_all(&dir)?;
        Ok(dir)
    }

    fn write_synthetic_binary(path: &Path) -> Result<()> {
        let mut buf = vec![0u8; 0x1000];
        for (i, b) in buf[0x400..0x1000].iter_mut().enumerate() {
            *b = ((i * 19 + 7) & 0xff) as u8;
        }
        let mut img = image::Image::from_buffer(&buf)?;
        {
            let m = img.borrow_manifest_mut()?;
            m.identifier = CHIP_BL0_IDENTIFIER;
            m.manifest_version.major = CHIP_MANIFEST_VERSION_MAJOR2;
            m.manifest_version.minor = CHIP_MANIFEST_VERSION_MINOR1;
            m.code_start = 0x400;
            m.code_end = 0x1000;
            m.entry_point = 0x400;
            m.signed_region_end = 0x1000;
            m.length = 0x1000;
        }
        img.write_to_file(path)?;
        Ok(())
    }

    #[test]
    fn test_manifest_update_verify_show_tier2_ecdsa_and_offline_attach() -> Result<()> {
        let dir = test_temp_dir("tier2_ecdsa")?;
        let raw_bin = dir.join("raw.bin");
        let signed_bin = dir.join("signed.bin");
        let presign_bin = dir.join("presign.bin");
        let attached_bin = dir.join("attached.bin");
        let manifest_path = dir.join("manifest.json");
        let sig_path = dir.join("payload.ecdsa_sig");

        write_synthetic_binary(&raw_bin)?;

        let root_ec = EcdsaPrivateKey::new();
        let interm_ec = EcdsaPrivateKey::new();
        let leaf_ec = EcdsaPrivateKey::new();
        let wrong_ec = EcdsaPrivateKey::new();

        let root_priv_path = dir.join("root.der");
        let interm_priv_path = dir.join("interm.der");
        let interm_pub_path = dir.join("interm.pub.der");
        let leaf_priv_path = dir.join("leaf.der");
        let leaf_pub_path = dir.join("leaf.pub.der");
        let wrong_priv_path = dir.join("wrong.der");

        root_ec.save(&root_priv_path)?;
        interm_ec.save(&interm_priv_path)?;
        interm_ec.public_key().save(&interm_pub_path)?;
        leaf_ec.save(&leaf_priv_path)?;
        leaf_ec.public_key().save(&leaf_pub_path)?;
        wrong_ec.save(&wrong_priv_path)?;

        let manifest_json = serde_json::json!({
            "identifier": format!("0x{:08x}", CHIP_BL0_IDENTIFIER),
            "security_version": "0x2",
            "max_key_version": "0x2",
            "extensions": [
                "spx_key", "spx_signature", "secver_write", "isfb", "isfb_erase",
                "owner_transfer_blob", "mldsa87_key", "mldsa87_signature",
                "delegation_cert", "delegation_cert_spx", null, null, null, null, null
            ],
            "extension_params": [
                {
                    "delegation_chain": {
                        "certs": [
                            {
                                "cert_type": "INTR",
                                "target_identifier": "OTB0",
                                "delegate_public_key": interm_pub_path,
                                "min_security_version": 0,
                                "max_security_version": 10
                            },
                            {
                                "cert_type": "LEAF",
                                "target_identifier": "OTB0",
                                "delegate_public_key": leaf_pub_path,
                                "min_security_version": 1,
                                "max_security_version": 5
                            }
                        ]
                    }
                }
            ]
        });
        std::fs::write(
            &manifest_path,
            serde_json::to_string_pretty(&manifest_json)?,
        )?;

        // 1. Mismatched Leaf --ecdsa-key must be rejected.
        let bad_cmd = ManifestUpdateCommand {
            image: raw_bin.clone(),
            manifest: Some(manifest_path.clone()),
            update_length: true,
            ecdsa_signature: None,
            spx_signature: None,
            mldsa_signature: None,
            ecdsa_key: Some(wrong_priv_path),
            spx_key: None,
            mldsa_key: None,
            root_ecdsa_key: Some(root_priv_path.clone()),
            root_spx_key: None,
            issuer_ecdsa_keys: vec![root_priv_path.clone(), interm_priv_path.clone()],
            issuer_spx_keys: vec![],
            domain: SpxDomain::Pure,
            spx_algorithm: SphincsPlus::Sha2128sSimple,
            spx_hash_reversal_bug: false,
            output: Some(signed_bin.clone()),
            private_keys_sign: true,
        };
        assert!(bad_cmd.execute().is_err());

        // 2. Online signing with --root-ecdsa-key + --issuer-ecdsa-keys + Leaf --ecdsa-key.
        let update_cmd = ManifestUpdateCommand {
            image: raw_bin.clone(),
            manifest: Some(manifest_path.clone()),
            update_length: true,
            ecdsa_signature: None,
            spx_signature: None,
            mldsa_signature: None,
            ecdsa_key: Some(leaf_priv_path.clone()),
            spx_key: None,
            mldsa_key: None,
            root_ecdsa_key: Some(root_priv_path.clone()),
            root_spx_key: None,
            issuer_ecdsa_keys: vec![root_priv_path.clone(), interm_priv_path.clone()],
            issuer_spx_keys: vec![],
            domain: SpxDomain::Pure,
            spx_algorithm: SphincsPlus::Sha2128sSimple,
            spx_hash_reversal_bug: false,
            output: Some(signed_bin.clone()),
            private_keys_sign: true,
        };
        update_cmd.execute()?;

        // Verify via ManifestVerifyCommand (ECDSA full chain, zero extra flags needed!).
        let verify_cmd = ManifestVerifyCommand {
            image: signed_bin.clone(),
            ecdsa: true,
            spx: false,
            root_spx_key: None,
            domain: SpxDomain::Pure,
            spx_hash_reversal_bug: false,
            mldsa: false,
        };
        verify_cmd.execute()?;

        // Show via ManifestShowCommand and serialize with serde_annotate without panic/truncation.
        let show_cmd = ManifestShowCommand {
            image: signed_bin.clone(),
        };
        let shown = show_cmd.execute()?;
        assert_eq!(shown.len(), 1);
        assert_eq!(shown[0].manifest.extension_params.len(), 1);
        let rendered = serde_annotate::serialize(&shown)?.to_json5().to_string();
        assert!(rendered.contains("DelegationChain"));
        assert!(rendered.contains("INTR"));
        assert!(rendered.contains("LEAF"));

        // 3. Offline pre-signing + post-signing signature attach (framing.bzl flow!):
        //    presign uses leaf PUBLIC key; external signer signs digest; second update attaches sig.
        let presign_cmd = ManifestUpdateCommand {
            image: raw_bin,
            manifest: Some(manifest_path),
            update_length: true,
            ecdsa_signature: None,
            spx_signature: None,
            mldsa_signature: None,
            ecdsa_key: Some(leaf_pub_path),
            spx_key: None,
            mldsa_key: None,
            root_ecdsa_key: Some(root_priv_path.clone()),
            root_spx_key: None,
            issuer_ecdsa_keys: vec![interm_priv_path], // depth 2 with private root_ecdsa_key!
            issuer_spx_keys: vec![],
            domain: SpxDomain::Pure,
            spx_algorithm: SphincsPlus::Sha2128sSimple,
            spx_hash_reversal_bug: false,
            output: Some(presign_bin.clone()),
            private_keys_sign: false,
        };
        presign_cmd.execute()?;

        let pre_img = image::Image::read_from_file(&presign_bin)?;
        let pre_signed_end = pre_img.borrow_manifest()?.signed_region_end;
        let pre_digest = pre_img.compute_digest()?;
        let payload_sig = leaf_ec.sign(&pre_digest)?;
        std::fs::write(&sig_path, payload_sig.to_vec()?)?;

        let attach_cmd = ManifestUpdateCommand {
            image: presign_bin,
            manifest: None,
            update_length: false,
            ecdsa_signature: Some(sig_path),
            spx_signature: None,
            mldsa_signature: None,
            ecdsa_key: None,
            spx_key: None,
            mldsa_key: None,
            root_ecdsa_key: None,
            root_spx_key: None,
            issuer_ecdsa_keys: vec![],
            issuer_spx_keys: vec![],
            domain: SpxDomain::Pure,
            spx_algorithm: SphincsPlus::Sha2128sSimple,
            spx_hash_reversal_bug: false,
            output: Some(attached_bin.clone()),
            private_keys_sign: true,
        };
        attach_cmd.execute()?;

        let attached_img = image::Image::read_from_file(&attached_bin)?;
        assert_eq!(
            attached_img.borrow_manifest()?.signed_region_end,
            pre_signed_end
        );
        ManifestVerifyCommand {
            image: attached_bin,
            ecdsa: true,
            spx: false,
            root_spx_key: None,
            domain: SpxDomain::Pure,
            spx_hash_reversal_bug: false,
            mldsa: false,
        }
        .execute()?;

        Ok(())
    }

    #[test]
    fn test_manifest_update_verify_show_tier2_hybrid_spx() -> Result<()> {
        let dir = test_temp_dir("tier2_hybrid_spx")?;
        let raw_bin = dir.join("raw.bin");
        let signed_bin = dir.join("signed_hybrid.bin");
        let manifest_path = dir.join("manifest_hybrid.json");

        write_synthetic_binary(&raw_bin)?;

        let root_ec = EcdsaPrivateKey::new();
        let interm_ec = EcdsaPrivateKey::new();
        let leaf_ec = EcdsaPrivateKey::new();
        let (root_spx_sk, root_spx_pk) = SpxSecretKey::new_keypair(SphincsPlus::Sha2128sSimple)?;
        let (interm_spx_sk, interm_spx_pk) =
            SpxSecretKey::new_keypair(SphincsPlus::Sha2128sSimple)?;
        let (leaf_spx_sk, leaf_spx_pk) = SpxSecretKey::new_keypair(SphincsPlus::Sha2128sSimple)?;

        let root_ec_path = dir.join("root_ec.der");
        let interm_ec_path = dir.join("interm_ec.der");
        let leaf_ec_path = dir.join("leaf_ec.der");
        let root_spx_sk_path = dir.join("root_spx.pem");
        let root_spx_pk_path = dir.join("root_spx.pub.pem");
        let interm_spx_sk_path = dir.join("interm_spx.pem");
        let leaf_spx_sk_path = dir.join("leaf_spx.pem");
        let interm_spx_pk_path = dir.join("interm_spx.pub.pem");
        let leaf_spx_pk_path = dir.join("leaf_spx.pub.pem");

        root_ec.save(&root_ec_path)?;
        interm_ec.save(&interm_ec_path)?;
        leaf_ec.save(&leaf_ec_path)?;
        root_spx_sk.write_pem_file(&root_spx_sk_path)?;
        root_spx_pk.write_pem_file(&root_spx_pk_path)?;
        interm_spx_sk.write_pem_file(&interm_spx_sk_path)?;
        interm_spx_pk.write_pem_file(&interm_spx_pk_path)?;
        leaf_spx_sk.write_pem_file(&leaf_spx_sk_path)?;
        leaf_spx_pk.write_pem_file(&leaf_spx_pk_path)?;

        let manifest_json = serde_json::json!({
            "identifier": format!("0x{:08x}", CHIP_BL0_IDENTIFIER),
            "security_version": "0x2",
            "max_key_version": "0x2",
            "extensions": [
                "spx_key", "spx_signature", "secver_write", "isfb", "isfb_erase",
                "owner_transfer_blob", "mldsa87_key", "mldsa87_signature",
                "delegation_cert", "delegation_cert_spx", null, null, null, null, null
            ],
            "extension_params": [
                {
                    "delegation_chain": {
                        "certs": [
                            {
                                "cert_type": "INTR",
                                "delegate_key_alg": "HybridSpxPrehash",
                                "target_identifier": "OTB0",
                                "delegate_public_key": interm_ec_path,
                                "min_security_version": 0,
                                "max_security_version": 10
                            },
                            {
                                "cert_type": "LEAF",
                                "delegate_key_alg": "HybridSpxPrehash",
                                "target_identifier": "OTB0",
                                "delegate_public_key": leaf_ec_path,
                                "min_security_version": 1,
                                "max_security_version": 5
                            }
                        ]
                    }
                },
                {
                    "delegation_chain_spx": {
                        "entries": [
                            { "delegate_spx_key": interm_spx_pk_path },
                            { "delegate_spx_key": leaf_spx_pk_path }
                        ]
                    }
                }
            ]
        });
        std::fs::write(
            &manifest_path,
            serde_json::to_string_pretty(&manifest_json)?,
        )?;

        // C3-M3: Delegated manifest update with no --root-ecdsa-key and fewer issuer keys than depth
        // must fail instead of leaving manifest.pub_key all-zero.
        assert!(
            ManifestUpdateCommand {
                image: raw_bin.clone(),
                manifest: Some(manifest_path.clone()),
                update_length: true,
                ecdsa_signature: None,
                spx_signature: None,
                mldsa_signature: None,
                ecdsa_key: Some(leaf_ec_path.clone()),
                spx_key: Some(leaf_spx_sk_path.clone()),
                mldsa_key: None,
                root_ecdsa_key: None,
                root_spx_key: Some(root_spx_sk_path.clone()),
                issuer_ecdsa_keys: vec![],
                issuer_spx_keys: vec![root_spx_sk_path.clone(), interm_spx_sk_path.clone()],
                domain: SpxDomain::PreHashedSha256,
                spx_algorithm: SphincsPlus::Sha2128sSimple,
                spx_hash_reversal_bug: false,
                output: Some(signed_bin.clone()),
                private_keys_sign: true,
            }
            .execute()
            .is_err()
        );

        // C3-M2: Mismatched --root-spx-key vs issuer_spx_keys[0] must fail.
        assert!(
            ManifestUpdateCommand {
                image: raw_bin.clone(),
                manifest: Some(manifest_path.clone()),
                update_length: true,
                ecdsa_signature: None,
                spx_signature: None,
                mldsa_signature: None,
                ecdsa_key: Some(leaf_ec_path.clone()),
                spx_key: Some(leaf_spx_sk_path.clone()),
                mldsa_key: None,
                root_ecdsa_key: Some(root_ec_path.clone()),
                root_spx_key: Some(interm_spx_pk_path),
                issuer_ecdsa_keys: vec![root_ec_path.clone(), interm_ec_path.clone()],
                issuer_spx_keys: vec![root_spx_sk_path.clone(), interm_spx_sk_path.clone()],
                domain: SpxDomain::PreHashedSha256,
                spx_algorithm: SphincsPlus::Sha2128sSimple,
                spx_hash_reversal_bug: false,
                output: Some(signed_bin.clone()),
                private_keys_sign: true,
            }
            .execute()
            .is_err()
        );

        ManifestUpdateCommand {
            image: raw_bin,
            manifest: Some(manifest_path),
            update_length: true,
            ecdsa_signature: None,
            spx_signature: None,
            mldsa_signature: None,
            ecdsa_key: Some(leaf_ec_path),
            spx_key: Some(leaf_spx_sk_path),
            mldsa_key: None,
            root_ecdsa_key: Some(root_ec_path.clone()),
            root_spx_key: Some(root_spx_sk_path.clone()),
            issuer_ecdsa_keys: vec![root_ec_path, interm_ec_path],
            issuer_spx_keys: vec![root_spx_sk_path, interm_spx_sk_path],
            domain: SpxDomain::PreHashedSha256,
            spx_algorithm: SphincsPlus::Sha2128sSimple,
            spx_hash_reversal_bug: false,
            output: Some(signed_bin.clone()),
            private_keys_sign: true,
        }
        .execute()?;

        // Verify slots: entries[0] empty (H2), entries[8] DLGC signed, entries[9] DLGS unsigned.
        let img = image::Image::read_from_file(&signed_bin)?;
        let m = img.borrow_manifest()?;
        assert_eq!(m.extensions.entries[0].identifier, 0);
        assert_eq!(m.extensions.entries[0].offset, 0);
        assert_eq!(
            m.extensions.entries[MANIFEST_EXT_TABLE_ENTRY_DELEGATION_CHAIN].identifier,
            MANIFEST_EXT_ID_DELEGATION_CERT
        );
        assert_eq!(
            m.extensions.entries[MANIFEST_EXT_TABLE_ENTRY_DELEGATION_CHAIN_PQ].identifier,
            MANIFEST_EXT_ID_DELEGATION_CERT_SPX
        );

        // Full ECDSA + Hybrid SPX verification via ManifestVerifyCommand.
        ManifestVerifyCommand {
            image: signed_bin.clone(),
            ecdsa: true,
            spx: true,
            root_spx_key: Some(root_spx_pk_path),
            domain: SpxDomain::PreHashedSha256,
            spx_hash_reversal_bug: false,
            mldsa: false,
        }
        .execute()?;

        // Show round-trip decodes both DLGC and DLGS cleanly.
        let shown = ManifestShowCommand { image: signed_bin }.execute()?;
        assert_eq!(shown.len(), 1);
        let rendered = serde_annotate::serialize(&shown)?.to_json5().to_string();
        assert!(rendered.contains("DelegationChain"));
        assert!(rendered.contains("DelegationChainSpx"));
        Ok(())
    }
}
