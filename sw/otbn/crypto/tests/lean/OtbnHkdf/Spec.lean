-- Copyright lowRISC contributors (OpenTitan project).
-- Licensed under the Apache License, Version 2.0, see LICENSE for details.
-- SPDX-License-Identifier: Apache-2.0

import Std.Tactic.BVDecide

/-
  Pure mathematical reference specifications for:
  - FIPS 180-4 SHA-256
  - RFC 2104 HMAC-SHA256
  - RFC 5869 HKDF-SHA256 (Extract & Expand)
-/

namespace OtbnHkdf.Spec

abbrev Byte := BitVec 8
abbrev Word32 := BitVec 32

def rotr32 (x : Word32) (n : Nat) : Word32 :=
  x.rotateRight n

def ch32 (x y z : Word32) : Word32 :=
  (x &&& y) ^^^ ((~~~x) &&& z)

def maj32 (x y z : Word32) : Word32 :=
  (x &&& y) ^^^ (x &&& z) ^^^ (y &&& z)

def bigSigma0 (x : Word32) : Word32 :=
  rotr32 x 2 ^^^ rotr32 x 13 ^^^ rotr32 x 22

def bigSigma1 (x : Word32) : Word32 :=
  rotr32 x 6 ^^^ rotr32 x 11 ^^^ rotr32 x 25

def smallSigma0 (x : Word32) : Word32 :=
  rotr32 x 7 ^^^ rotr32 x 18 ^^^ (x >>> 3)

def smallSigma1 (x : Word32) : Word32 :=
  rotr32 x 17 ^^^ rotr32 x 19 ^^^ (x >>> 10)

def sha256IV : Array Word32 := #[
  0x6a09e667#32, 0xbb67ae85#32, 0x3c6ef372#32, 0xa54ff53a#32,
  0x510e527f#32, 0x9b05688c#32, 0x1f83d9ab#32, 0x5be0cd19#32
]

def sha256K : Array Word32 := #[
  0x428a2f98#32, 0x71374491#32, 0xb5c0fbcf#32, 0xe9b5dba5#32,
  0x3956c25b#32, 0x59f111f1#32, 0x923f82a4#32, 0xab1c5ed5#32,
  0xd807aa98#32, 0x12835b01#32, 0x243185be#32, 0x550c7dc3#32,
  0x72be5d74#32, 0x80deb1fe#32, 0x9bdc06a7#32, 0xc19bf174#32,
  0xe49b69c1#32, 0xefbe4786#32, 0x0fc19dc6#32, 0x240ca1cc#32,
  0x2de92c6f#32, 0x4a7484aa#32, 0x5cb0a9dc#32, 0x76f988da#32,
  0x983e5152#32, 0xa831c66d#32, 0xb00327c8#32, 0xbf597fc7#32,
  0xc6e00bf3#32, 0xd5a79147#32, 0x06ca6351#32, 0x14292967#32,
  0x27b70a85#32, 0x2e1b2138#32, 0x4d2c6dfc#32, 0x53380d13#32,
  0x650a7354#32, 0x766a0abb#32, 0x81c2c92e#32, 0x92722c85#32,
  0xa2bfe8a1#32, 0xa81a664b#32, 0xc24b8b70#32, 0xc76c51a3#32,
  0xd192e819#32, 0xd6990624#32, 0xf40e3585#32, 0x106aa070#32,
  0x19a4c116#32, 0x1e376c08#32, 0x2748774c#32, 0x34b0bcb5#32,
  0x391c0cb3#32, 0x4ed8aa4a#32, 0x5b9cca4f#32, 0x682e6ff3#32,
  0x748f82ee#32, 0x78a5636f#32, 0x84c87814#32, 0x8cc70208#32,
  0x90befffa#32, 0xa4506ceb#32, 0xbef9a3f7#32, 0xc67178f2#32
]

structure ShaState where
  a : Word32
  b : Word32
  c : Word32
  d : Word32
  e : Word32
  f : Word32
  g : Word32
  h : Word32
  deriving DecidableEq, Repr

def initShaState : ShaState :=
  { a := sha256IV[0]!, b := sha256IV[1]!, c := sha256IV[2]!, d := sha256IV[3]!
  , e := sha256IV[4]!, f := sha256IV[5]!, g := sha256IV[6]!, h := sha256IV[7]! }

def addShaState (s1 s2 : ShaState) : ShaState :=
  { a := s1.a + s2.a, b := s1.b + s2.b, c := s1.c + s2.c, d := s1.d + s2.d
  , e := s1.e + s2.e, f := s1.f + s2.f, g := s1.g + s2.g, h := s1.h + s2.h }

/-- One FIPS 180-4 SHA-256 compression round. -/
def sha256Round (st : ShaState) (k w : Word32) : ShaState :=
  let t1 := st.h + bigSigma1 st.e + ch32 st.e st.f st.g + k + w
  let t2 := bigSigma0 st.a + maj32 st.a st.b st.c
  { a := t1 + t2
  , b := st.a
  , c := st.b
  , d := st.c
  , e := st.d + t1
  , f := st.e
  , g := st.f
  , h := st.g }

/-- Build FIPS 180-4 64-word message schedule W[0..63] linearly. -/
def buildSchedule (block : Fin 16 → Word32) : Array Word32 :=
  let init := Array.ofFn block
  (List.range 48).foldl (fun arr i =>
    let t := i + 16
    let w := smallSigma1 arr[t - 2]! + arr[t - 7]! + smallSigma0 arr[t - 15]! + arr[t - 16]!
    arr.push w) init

/-- Execute 64 rounds of SHA-256 compression on a 16-word block. -/
def sha256Compress (st : ShaState) (block : Fin 16 → Word32) : ShaState :=
  let w := buildSchedule block
  let final := (List.range 64).foldl (fun cur t =>
    sha256Round cur sha256K[t]! w[t]!) st
  addShaState st final

def bytesToBeWord32 (b0 b1 b2 b3 : Byte) : Word32 :=
  (b0.zeroExtend 32 <<< 24) |||
  (b1.zeroExtend 32 <<< 16) |||
  (b2.zeroExtend 32 <<< 8)  |||
  (b3.zeroExtend 32)

def word32ToBeBytes (w : Word32) : List Byte :=
  [ (w >>> 24).truncate 8
  , (w >>> 16).truncate 8
  , (w >>> 8).truncate 8
  , w.truncate 8 ]

def shaStateToBeBytes (st : ShaState) : List Byte :=
  word32ToBeBytes st.a ++ word32ToBeBytes st.b ++
  word32ToBeBytes st.c ++ word32ToBeBytes st.d ++
  word32ToBeBytes st.e ++ word32ToBeBytes st.f ++
  word32ToBeBytes st.g ++ word32ToBeBytes st.h

/-- FIPS 180-4 padding: msg || 0x80 || 0x00^k || uint64_be(8 * msg.length). -/
def sha256Pad (msg : List Byte) : List Byte :=
  let len := msg.length
  let bitLen : BitVec 64 := BitVec.ofNat 64 (len * 8)
  let rem := (len + 1) % 64
  let zeroCount := if rem ≤ 56 then 56 - rem else 64 + 56 - rem
  let lenBytes : List Byte :=
    [ (bitLen >>> 56).truncate 8
    , (bitLen >>> 48).truncate 8
    , (bitLen >>> 40).truncate 8
    , (bitLen >>> 32).truncate 8
    , (bitLen >>> 24).truncate 8
    , (bitLen >>> 16).truncate 8
    , (bitLen >>> 8).truncate 8
    , bitLen.truncate 8 ]
  msg ++ [0x80#8] ++ List.replicate zeroCount 0x00#8 ++ lenBytes

def blockAt (padded : List Byte) (blockIdx : Nat) : Fin 16 → Word32 :=
  fun i =>
    let base := blockIdx * 64 + i.val * 4
    bytesToBeWord32
      (padded.getD base 0#8)
      (padded.getD (base + 1) 0#8)
      (padded.getD (base + 2) 0#8)
      (padded.getD (base + 3) 0#8)

def sha256Blocks (st : ShaState) (padded : List Byte) (numBlocks : Nat) : ShaState :=
  (List.range numBlocks).foldl (fun cur idx => sha256Compress cur (blockAt padded idx)) st

/-- FIPS 180-4 SHA-256 on an arbitrary byte list. -/
def sha256 (msg : List Byte) : List Byte :=
  let padded := sha256Pad msg
  let numBlocks := padded.length / 64
  shaStateToBeBytes (sha256Blocks initShaState padded numBlocks)

/-- RFC 2104 HMAC-SHA256 for keys of length <= 64 bytes (zero-padded to 64 bytes). -/
def padKey64 (key : List Byte) : List Byte :=
  if key.length ≤ 64 then
    key ++ List.replicate (64 - key.length) 0x00#8
  else
    let h := sha256 key
    h ++ List.replicate 32 0x00#8

def xorByteList (a : List Byte) (b : Byte) : List Byte :=
  a.map (· ^^^ b)

def hmacSha256 (key msg : List Byte) : List Byte :=
  let k0 := padKey64 key
  let inner := sha256 (xorByteList k0 0x36#8 ++ msg)
  sha256 (xorByteList k0 0x5c#8 ++ inner)

/-- RFC 5869 HKDF-Extract(salt, IKM). -/
def hkdfExtract (salt ikm : List Byte) : List Byte :=
  hmacSha256 salt ikm

/-- RFC 5869 HKDF-Expand: T(0) = [], T(i) = HMAC-SHA256(PRK, T(i-1) || info || byte(i)). -/
def hkdfExpandBlock (prk info : List Byte) : Nat → List Byte
  | 0 => []
  | i + 1 =>
    let prev := hkdfExpandBlock prk info i
    hmacSha256 prk (prev ++ info ++ [BitVec.ofNat 8 (i + 1)])

/-- Concatenation T(1) || T(2) || ... || T(N). -/
def hkdfExpandBlocks (prk info : List Byte) : Nat → List Byte
  | 0 => []
  | n + 1 => hkdfExpandBlocks prk info n ++ hkdfExpandBlock prk info (n + 1)

-- Sanity check: RFC 5869 Section A.1 Test Case 1
private def rfc5869_ikm : List Byte := List.replicate 22 0x0b#8
private def rfc5869_salt : List Byte :=
  [0x00#8, 0x01#8, 0x02#8, 0x03#8, 0x04#8, 0x05#8, 0x06#8,
   0x07#8, 0x08#8, 0x09#8, 0x0a#8, 0x0b#8, 0x0c#8]
private def rfc5869_info : List Byte :=
  [0xf0#8, 0xf1#8, 0xf2#8, 0xf3#8, 0xf4#8, 0xf5#8, 0xf6#8, 0xf7#8, 0xf8#8, 0xf9#8]

private def rfc5869_expected_prk : List Byte :=
  [0x07#8, 0x77#8, 0x09#8, 0x36#8, 0x2c#8, 0x2e#8, 0x32#8, 0xdf#8,
   0x0d#8, 0xdc#8, 0x3f#8, 0x0d#8, 0xc4#8, 0x7b#8, 0xba#8, 0x63#8,
   0x90#8, 0xb6#8, 0xc7#8, 0x3b#8, 0xb5#8, 0x0f#8, 0x9c#8, 0x31#8,
   0x22#8, 0xec#8, 0x84#8, 0x4a#8, 0xd7#8, 0xc2#8, 0xb3#8, 0xe5#8]

private def rfc5869_expected_t1 : List Byte :=
  [0x3c#8, 0xb2#8, 0x5f#8, 0x25#8, 0xfa#8, 0xac#8, 0xd5#8, 0x7a#8,
   0x90#8, 0x43#8, 0x4f#8, 0x64#8, 0xd0#8, 0x36#8, 0x2f#8, 0x2a#8,
   0x2d#8, 0x2d#8, 0x0a#8, 0x90#8, 0xcf#8, 0x1a#8, 0x5a#8, 0x4c#8,
   0x5d#8, 0xb0#8, 0x2d#8, 0x56#8, 0xec#8, 0xc4#8, 0xc5#8, 0xbf#8]

private def rfc5869_expected_t2 : List Byte :=
  [0x34#8, 0x00#8, 0x72#8, 0x08#8, 0xd5#8, 0xb8#8, 0x87#8, 0x18#8,
   0x58#8, 0x65#8, 0xb4#8, 0xb0#8, 0xa8#8, 0x5a#8, 0x99#8, 0x3b#8,
   0x89#8, 0xb9#8, 0xb6#8, 0x56#8, 0x83#8, 0xd6#8, 0x0f#8, 0x01#8,
   0x06#8, 0xd2#8, 0x8f#8, 0xff#8, 0x03#8, 0x9d#8, 0x0b#8, 0x6f#8]

theorem spec_matches_rfc5869_tc1 :
    hkdfExtract rfc5869_salt rfc5869_ikm = rfc5869_expected_prk ∧
    hkdfExpandBlocks (hkdfExtract rfc5869_salt rfc5869_ikm) rfc5869_info 2 =
      rfc5869_expected_t1 ++ rfc5869_expected_t2 := by
  native_decide

end OtbnHkdf.Spec
