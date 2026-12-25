// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

use anyhow::Result;
use ot_certs::codegen::generate_cert;
use ot_certs::template::subst::{Subst, SubstData, SubstValue};
use ot_certs::template::{Template, Value};
use ot_certs::x509;

const MLDSA_44_CERT: &str = include_str!("mldsa_44.hjson");
const MLDSA_65_CERT: &str = include_str!("mldsa_65.hjson");
const MLDSA_87_CERT: &str = include_str!("mldsa_87.hjson");

fn make_mldsa_template(
    algorithm: &str,
    pk_decl: &str,
    sig_decl: &str,
    include_sig_value: bool,
) -> String {
    let sig_value = if include_sig_value {
        r#"value: { var: "mldsa_sig" }"#
    } else {
        ""
    };
    format!(
        r#"
    {{
        name: "mldsa_custom",
        variables: {{
            mldsa_pub_key: {{ {pk_decl} }},
            mldsa_sig: {{ {sig_decl} }}
        }},
        certificate: {{
            serial_number: 1,
            issuer: [{{ common_name: "Test" }}],
            subject: [{{ common_name: "Test" }}],
            not_before: "20230101000000Z",
            not_after: "99991231235959Z",
            subject_public_key_info: {{
                algorithm: "{algorithm}",
                public_key: {{ var: "mldsa_pub_key" }},
            }},
            signature: {{
                algorithm: "{algorithm}",
                {sig_value}
            }}
        }}
    }}
    "#
    )
}

#[test]
fn test_mldsa_codegen() -> Result<()> {
    for (tmpl_str, tmpl_path, name) in [
        (MLDSA_44_CERT, "tests/mldsa_44.hjson", "mldsa_44"),
        (MLDSA_65_CERT, "tests/mldsa_65.hjson", "mldsa_65"),
        (MLDSA_87_CERT, "tests/mldsa_87.hjson", "mldsa_87"),
    ] {
        let tmpl = Template::from_hjson_str(tmpl_str)?;
        let codegen = generate_cert(tmpl_path, &tmpl)?;
        assert!(codegen.source_h.contains(&format!("{name}_tbs_values_t")));
        assert!(codegen.source_h.contains(&format!("{name}_sig_values_t")));
        assert!(codegen.source_h.contains(&format!("{name}_build_tbs")));
        assert!(codegen.source_h.contains(&format!("{name}_build_cert")));
        assert!(codegen.source_h.contains("uint8_t *mldsa_pub_key;"));
        assert!(codegen.source_h.contains("uint8_t *mldsa_sig;"));
    }
    Ok(())
}

#[test]
fn test_mldsa_random_test_sizes() -> Result<()> {
    for (tmpl_str, expected_pk, expected_sig) in [
        (MLDSA_44_CERT, 1312usize, 2420usize),
        (MLDSA_65_CERT, 1952usize, 3309usize),
        (MLDSA_87_CERT, 2592usize, 4627usize),
    ] {
        let tmpl = Template::from_hjson_str(tmpl_str)?;
        let random_data = tmpl.random_test()?;
        let Some(SubstValue::ByteArray(pk)) = random_data.values.get("mldsa_pub_key") else {
            panic!("mldsa_pub_key missing or not a ByteArray");
        };
        let Some(SubstValue::ByteArray(sig)) = random_data.values.get("mldsa_sig") else {
            panic!("mldsa_sig missing or not a ByteArray");
        };
        assert_eq!(pk.len(), expected_pk);
        assert_eq!(sig.len(), expected_sig);
    }
    Ok(())
}

#[test]
fn test_mldsa_invalid_pubkey_sizes_and_types() {
    for (algo, pk_len, sig_len, label) in [
        ("mldsa-44", 1312usize, 2420usize, "ML-DSA-44"),
        ("mldsa-65", 1952usize, 3309usize, "ML-DSA-65"),
        ("mldsa-87", 2592usize, 4627usize, "ML-DSA-87"),
    ] {
        for bad_len in [pk_len - 1, pk_len + 1] {
            let hjson = make_mldsa_template(
                algo,
                &format!(r#"type: "byte-array", exact-size: {bad_len}"#),
                &format!(r#"type: "byte-array", exact-size: {sig_len}"#),
                true,
            );
            let err = Template::from_hjson_str(&hjson)
                .expect_err("invalid pubkey size must fail")
                .to_string();
            assert!(
                err.contains(&format!(
                    "variable 'mldsa_pub_key' used in {label} public key must have exact-size {pk_len}"
                )),
                "unexpected error: {err}"
            );
        }

        // Range-size and non-ByteArray variable types must be rejected.
        let range_hjson = make_mldsa_template(
            algo,
            &format!(
                r#"type: "byte-array", range-size: [{}, {}]"#,
                pk_len - 1,
                pk_len
            ),
            &format!(r#"type: "byte-array", exact-size: {sig_len}"#),
            true,
        );
        assert!(Template::from_hjson_str(&range_hjson).is_err());

        let string_hjson = make_mldsa_template(
            algo,
            &format!(r#"type: "string", exact-size: {pk_len}"#),
            &format!(r#"type: "byte-array", exact-size: {sig_len}"#),
            true,
        );
        assert!(Template::from_hjson_str(&string_hjson).is_err());

        let int_hjson = make_mldsa_template(
            algo,
            &format!(r#"type: "integer", exact-size: {pk_len}"#),
            &format!(r#"type: "byte-array", exact-size: {sig_len}"#),
            true,
        );
        assert!(Template::from_hjson_str(&int_hjson).is_err());
    }
}

#[test]
fn test_mldsa_invalid_sig_sizes_and_optional_sig() {
    for (algo, pk_len, sig_len, label) in [
        ("mldsa-44", 1312usize, 2420usize, "ML-DSA-44"),
        ("mldsa-65", 1952usize, 3309usize, "ML-DSA-65"),
        ("mldsa-87", 2592usize, 4627usize, "ML-DSA-87"),
    ] {
        for bad_len in [sig_len - 1, sig_len + 1] {
            let hjson = make_mldsa_template(
                algo,
                &format!(r#"type: "byte-array", exact-size: {pk_len}"#),
                &format!(r#"type: "byte-array", exact-size: {bad_len}"#),
                true,
            );
            let err = Template::from_hjson_str(&hjson)
                .expect_err("invalid sig size must fail")
                .to_string();
            assert!(
                err.contains(&format!(
                    "variable 'mldsa_sig' used in {label} signature must have exact-size {sig_len}"
                )),
                "unexpected error: {err}"
            );
        }

        let range_sig_hjson = make_mldsa_template(
            algo,
            &format!(r#"type: "byte-array", exact-size: {pk_len}"#),
            &format!(
                r#"type: "byte-array", range-size: [{}, {}]"#,
                sig_len - 1,
                sig_len
            ),
            true,
        );
        assert!(Template::from_hjson_str(&range_sig_hjson).is_err());

        let string_sig_hjson = make_mldsa_template(
            algo,
            &format!(r#"type: "byte-array", exact-size: {pk_len}"#),
            &format!(r#"type: "string", exact-size: {sig_len}"#),
            true,
        );
        assert!(Template::from_hjson_str(&string_sig_hjson).is_err());

        let int_sig_hjson = make_mldsa_template(
            algo,
            &format!(r#"type: "byte-array", exact-size: {pk_len}"#),
            &format!(r#"type: "integer", exact-size: {sig_len}"#),
            true,
        );
        assert!(Template::from_hjson_str(&int_sig_hjson).is_err());

        // Omitting the optional signature value must be accepted and produce a
        // zero-filled RFC 9881 signature of the parameter set's fixed length.
        let no_sig_hjson = make_mldsa_template(
            algo,
            &format!(r#"type: "byte-array", exact-size: {pk_len}"#),
            &format!(r#"type: "byte-array", exact-size: {sig_len}"#),
            false,
        );
        let tmpl = Template::from_hjson_str(&no_sig_hjson).unwrap();
        let mut data = SubstData::new();
        data.values.insert(
            "mldsa_pub_key".into(),
            SubstValue::ByteArray(vec![0x55; pk_len]),
        );
        let populated = tmpl.subst(&data).unwrap();
        let der = x509::generate_certificate(&populated).unwrap();
        let parsed = x509::parse_certificate(&der).unwrap();
        let expected_sig = match sig_len {
            2420 => ot_certs::template::Signature::Mldsa44 {
                value: Some(Value::Literal(vec![0u8; 2420])),
            },
            3309 => ot_certs::template::Signature::Mldsa65 {
                value: Some(Value::Literal(vec![0u8; 3309])),
            },
            4627 => ot_certs::template::Signature::Mldsa87 {
                value: Some(Value::Literal(vec![0u8; 4627])),
            },
            _ => unreachable!(),
        };
        assert_eq!(parsed.signature, expected_sig);
    }
}

#[test]
fn test_mldsa_deterministic_roundtrip_parse() -> Result<()> {
    let pattern = |len: usize, seed: usize| -> Vec<u8> {
        (0..len).map(|i| ((i + seed) % 251) as u8).collect()
    };
    for (tmpl_str, pk_len, sig_len) in [
        (MLDSA_44_CERT, 1312usize, 2420usize),
        (MLDSA_65_CERT, 1952usize, 3309usize),
        (MLDSA_87_CERT, 2592usize, 4627usize),
    ] {
        let tmpl = Template::from_hjson_str(tmpl_str)?;
        let mut data = SubstData::new();
        data.values
            .insert("serial_number".into(), SubstValue::Uint32(0x12345678));
        data.values.insert(
            "not_before".into(),
            SubstValue::String("20240101000000Z".into()),
        );
        data.values.insert(
            "not_after".into(),
            SubstValue::String("99991231235959Z".into()),
        );
        data.values
            .insert("pub_key_id".into(), SubstValue::ByteArray(pattern(20, 1)));
        data.values
            .insert("auth_key_id".into(), SubstValue::ByteArray(pattern(20, 29)));
        data.values.insert(
            "mldsa_pub_key".into(),
            SubstValue::ByteArray(pattern(pk_len, 61)),
        );
        data.values.insert(
            "mldsa_sig".into(),
            SubstValue::ByteArray(pattern(sig_len, 113)),
        );

        let populated = tmpl.subst(&data)?;
        let der = x509::generate_certificate(&populated)?;
        let parsed = x509::parse_certificate(&der)?;
        assert_eq!(parsed, populated.certificate);
    }
    Ok(())
}
