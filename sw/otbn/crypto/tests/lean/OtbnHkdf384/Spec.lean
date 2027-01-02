-- Copyright lowRISC contributors (OpenTitan project).
-- Licensed under the Apache License, Version 2.0, see LICENSE for details.
-- SPDX-License-Identifier: Apache-2.0

/-
  Cryptographic reference specifications for:
    - SHA-384 (FIPS 180-4)
    - HMAC-SHA384 (RFC 2104)
    - HKDF-SHA384 (RFC 5869: HKDF-Extract and HKDF-Expand)
-/
import OtbnHkdf.Spec

namespace OtbnHkdf384.Spec

open OtbnHkdf.Spec (Byte xorByteList)

abbrev Word64 := BitVec 64

/-- 64-bit right rotation. -/
@[inline] def rotr64 (x : Word64) (n : Nat) : Word64 :=
  x.rotateRight n

/-- SHA-384/512 Choose: `Ch(x, y, z) = (x & y) ^ (~x & z) = (x & (y ^ z)) ^ z`. -/
@[inline] def sha512Ch (x y z : Word64) : Word64 :=
  (x &&& y) ^^^ ((~~~x) &&& z)

/-- SHA-384/512 Majority: `Maj(x, y, z) = (x & y) ^ (x & z) ^ (y & z)`. -/
@[inline] def sha512Maj (x y z : Word64) : Word64 :=
  (x &&& y) ^^^ (x &&& z) ^^^ (y &&& z)

/-- SHA-384/512 `Σ0(x) = ROTR^28(x) ^ ROTR^34(x) ^ ROTR^39(x)`. -/
@[inline] def sha512BigSigma0 (x : Word64) : Word64 :=
  rotr64 x 28 ^^^ rotr64 x 34 ^^^ rotr64 x 39

/-- SHA-384/512 `Σ1(x) = ROTR^14(x) ^ ROTR^18(x) ^ ROTR^41(x)`. -/
@[inline] def sha512BigSigma1 (x : Word64) : Word64 :=
  rotr64 x 14 ^^^ rotr64 x 18 ^^^ rotr64 x 41

/-- SHA-384/512 `σ0(x) = ROTR^1(x) ^ ROTR^8(x) ^ SHR^7(x)`. -/
@[inline] def sha512SmallSigma0 (x : Word64) : Word64 :=
  rotr64 x 1 ^^^ rotr64 x 8 ^^^ (x >>> 7)

/-- SHA-384/512 `σ1(x) = ROTR^19(x) ^ ROTR^61(x) ^ SHR^6(x)`. -/
@[inline] def sha512SmallSigma1 (x : Word64) : Word64 :=
  rotr64 x 19 ^^^ rotr64 x 61 ^^^ (x >>> 6)

/-- FIPS 180-4 SHA-384/512 80 round constants `K[0..79]`. -/
def sha512K : Array Word64 := #[
  0x428a2f98d728ae22#64, 0x7137449123ef65cd#64, 0xb5c0fbcfec4d3b2f#64, 0xe9b5dba58189dbbc#64,
  0x3956c25bf348b538#64, 0x59f111f1b605d019#64, 0x923f82a4af194f9b#64, 0xab1c5ed5da6d8118#64,
  0xd807aa98a3030242#64, 0x12835b0145706fbe#64, 0x243185be4ee4b28c#64, 0x550c7dc3d5ffb4e2#64,
  0x72be5d74f27b896f#64, 0x80deb1fe3b1696b1#64, 0x9bdc06a725c71235#64, 0xc19bf174cf692694#64,
  0xe49b69c19ef14ad2#64, 0xefbe4786384f25e3#64, 0x0fc19dc68b8cd5b5#64, 0x240ca1cc77ac9c65#64,
  0x2de92c6f592b0275#64, 0x4a7484aa6ea6e483#64, 0x5cb0a9dcbd41fbd4#64, 0x76f988da831153b5#64,
  0x983e5152ee66dfab#64, 0xa831c66d2db43210#64, 0xb00327c898fb213f#64, 0xbf597fc7beef0ee4#64,
  0xc6e00bf33da88fc2#64, 0xd5a79147930aa725#64, 0x06ca6351e003826f#64, 0x142929670a0e6e70#64,
  0x27b70a8546d22ffc#64, 0x2e1b21385c26c926#64, 0x4d2c6dfc5ac42aed#64, 0x53380d139d95b3df#64,
  0x650a73548baf63de#64, 0x766a0abb3c77b2a8#64, 0x81c2c92e47edaee6#64, 0x92722c851482353b#64,
  0xa2bfe8a14cf10364#64, 0xa81a664bbc423001#64, 0xc24b8b70d0f89791#64, 0xc76c51a30654be30#64,
  0xd192e819d6ef5218#64, 0xd69906245565a910#64, 0xf40e35855771202a#64, 0x106aa07032bbd1b8#64,
  0x19a4c116b8d2d0c8#64, 0x1e376c085141ab53#64, 0x2748774cdf8eeb99#64, 0x34b0bcb5e19b48a8#64,
  0x391c0cb3c5c95a63#64, 0x4ed8aa4ae3418acb#64, 0x5b9cca4f7763e373#64, 0x682e6ff3d6b2b8a3#64,
  0x748f82ee5defb2fc#64, 0x78a5636f43172f60#64, 0x84c87814a1f0ab72#64, 0x8cc702081a6439ec#64,
  0x90befffa23631e28#64, 0xa4506cebde82bde9#64, 0xbef9a3f7b2c67915#64, 0xc67178f2e372532b#64,
  0xca273eceea26619c#64, 0xd186b8c721c0c207#64, 0xeada7dd6cde0eb1e#64, 0xf57d4f7fee6ed178#64,
  0x06f067aa72176fba#64, 0x0a637dc5a2c898a6#64, 0x113f9804bef90dae#64, 0x1b710b35131c471b#64,
  0x28db77f523047d84#64, 0x32caab7b40c72493#64, 0x3c9ebe0a15c9bebc#64, 0x431d67c49c100d4c#64,
  0x4cc5d4becb3e42b6#64, 0x597f299cfc657e2a#64, 0x5fcb6fab3ad6faec#64, 0x6c44198c4a475817#64
]

/-- 8-word SHA-384/512 working state `(a, b, c, d, e, f, g, h)`. -/
structure Sha384State where
  a : Word64
  b : Word64
  c : Word64
  d : Word64
  e : Word64
  f : Word64
  g : Word64
  h : Word64
  deriving DecidableEq, Repr

/-- FIPS 180-4 SHA-384 Initial Hash Value `H^(0)`. -/
def initSha384State : Sha384State := {
  a := 0xcbbb9d5dc1059ed8#64
  b := 0x629a292a367cd507#64
  c := 0x9159015a3070dd17#64
  d := 0x152fecd8f70e5939#64
  e := 0x67332667ffc00b31#64
  f := 0x8eb44a8768581511#64
  g := 0xdb0c2e0d64f98fa7#64
  h := 0x47b5481dbefa4fa4#64
}

/-- One SHA-384/512 compression round given round constant `k` and schedule word `w`. -/
def sha384Round (st : Sha384State) (k w : Word64) : Sha384State :=
  let t1 := st.h + sha512BigSigma1 st.e + sha512Ch st.e st.f st.g + k + w
  let t2 := sha512BigSigma0 st.a + sha512Maj st.a st.b st.c
  { a := t1 + t2
    b := st.a
    c := st.b
    d := st.c
    e := st.d + t1
    f := st.e
    g := st.f
    h := st.g }

/-- 80-word message schedule `W[0..79]` for a 16-word (1024-bit) block `M`. -/
def sha384ScheduleWord (block : Fin 16 → Word64) : Nat → Word64
  | t =>
    if h : t < 16 then
      block ⟨t, h⟩
    else
      sha512SmallSigma1 (sha384ScheduleWord block (t - 2)) +
      sha384ScheduleWord block (t - 7) +
      sha512SmallSigma0 (sha384ScheduleWord block (t - 15)) +
      sha384ScheduleWord block (t - 16)
termination_by t => t

/-- Compress one 1024-bit block (`16 × Word64`) into `st`. -/
def sha384Compress (st : Sha384State) (block : Fin 16 → Word64) : Sha384State :=
  let final := (List.range 80).foldl
    (fun s t => sha384Round s (sha512K.getD t 0#64) (sha384ScheduleWord block t))
    st
  { a := st.a + final.a
    b := st.b + final.b
    c := st.c + final.c
    d := st.d + final.d
    e := st.e + final.e
    f := st.f + final.f
    g := st.g + final.g
    h := st.h + final.h }

/-- Encode a 64-bit word into 8 big-endian bytes. -/
def word64ToBeBytes (w : Word64) : List Byte :=
  [ (w >>> 56).truncate 8, (w >>> 48).truncate 8, (w >>> 40).truncate 8, (w >>> 32).truncate 8,
    (w >>> 24).truncate 8, (w >>> 16).truncate 8, (w >>> 8).truncate 8, w.truncate 8 ]

/-- Decode 8 big-endian bytes into a 64-bit word. -/
def beBytesToWord64 (b0 b1 b2 b3 b4 b5 b6 b7 : Byte) : Word64 :=
  (b0.zeroExtend 64 <<< 56) ||| (b1.zeroExtend 64 <<< 48) |||
  (b2.zeroExtend 64 <<< 40) ||| (b3.zeroExtend 64 <<< 32) |||
  (b4.zeroExtend 64 <<< 24) ||| (b5.zeroExtend 64 <<< 16) |||
  (b6.zeroExtend 64 <<< 8)  ||| b7.zeroExtend 64

/-- Serialize the truncated 384-bit SHA-384 digest (`a..f`, 48 big-endian bytes). -/
def sha384StateToBeBytes (st : Sha384State) : List Byte :=
  word64ToBeBytes st.a ++ word64ToBeBytes st.b ++ word64ToBeBytes st.c ++
  word64ToBeBytes st.d ++ word64ToBeBytes st.e ++ word64ToBeBytes st.f

/-- FIPS 180-4 SHA-384/512 padding (128-byte blocks, 128-bit big-endian bit length). -/
def sha384Pad (msg : List Byte) : List Byte :=
  let bitLen : BitVec 128 := BitVec.ofNat 128 (msg.length * 8)
  let rem := (msg.length + 1) % 128
  let zeroCount := if rem ≤ 112 then 112 - rem else 128 + 112 - rem
  let lenBytes : List Byte := (List.range 16).map fun j =>
    (bitLen >>> ((15 - j) * 8)).truncate 8
  msg ++ [0x80#8] ++ List.replicate zeroCount 0x00#8 ++ lenBytes

/-- Extract block `blkIdx` (16 big-endian 64-bit words) from a padded byte list. -/
def sha384BlockAt (padded : List Byte) (blkIdx : Nat) : Fin 16 → Word64 :=
  fun i =>
    let off := blkIdx * 128 + i.val * 8
    beBytesToWord64
      (padded.getD off 0#8) (padded.getD (off + 1) 0#8)
      (padded.getD (off + 2) 0#8) (padded.getD (off + 3) 0#8)
      (padded.getD (off + 4) 0#8) (padded.getD (off + 5) 0#8)
      (padded.getD (off + 6) 0#8) (padded.getD (off + 7) 0#8)

/-- Process `numBlocks` 128-byte blocks sequentially from `padded`. -/
def sha384Blocks (st : Sha384State) (padded : List Byte) (numBlocks : Nat) : Sha384State :=
  (List.range numBlocks).foldl (fun s idx => sha384Compress s (sha384BlockAt padded idx)) st

/-- Full FIPS 180-4 SHA-384 digest (48 bytes). -/
def sha384 (msg : List Byte) : List Byte :=
  let padded := sha384Pad msg
  let numBlocks := padded.length / 128
  sha384StateToBeBytes (sha384Blocks initSha384State padded numBlocks)

/-- RFC 2104 key block preparation for SHA-384 (`B = 128` bytes). -/
def padKey128 (key : List Byte) : List Byte :=
  let k0 := if key.length > 128 then sha384 key else key
  k0 ++ List.replicate (128 - k0.length) 0x00#8

/-- RFC 2104 HMAC-SHA384 (48 bytes). -/
def hmacSha384 (key msg : List Byte) : List Byte :=
  let k0 := padKey128 key
  let inner := sha384 (xorByteList k0 0x36#8 ++ msg)
  sha384 (xorByteList k0 0x5c#8 ++ inner)

/-- RFC 5869 HKDF-Extract with SHA-384: `PRK = HMAC-SHA384(salt, IKM)`. -/
def hkdfExtract384 (salt ikm : List Byte) : List Byte :=
  hmacSha384 salt ikm

/-- RFC 5869 HKDF-Expand block `T(i)` (1-indexed; `T(0) = []`). -/
def hkdfExpandBlock384 (prk info : List Byte) : Nat → List Byte
  | 0 => []
  | n + 1 =>
    let prev := hkdfExpandBlock384 prk info n
    hmacSha384 prk (prev ++ info ++ [BitVec.ofNat 8 (n + 1)])

/-- RFC 5869 HKDF-Expand output for `N` full 48-byte blocks: `T(1) || ... || T(N)`. -/
def hkdfExpandBlocks384 (prk info : List Byte) (numBlocks : Nat) : List Byte :=
  ((List.range numBlocks).map (fun i => hkdfExpandBlock384 prk info (i + 1))).flatten

end OtbnHkdf384.Spec
