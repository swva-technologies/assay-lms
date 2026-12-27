/-
Copyright (c) 2026 swva-technologies. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Mathlib.Data.Nat.Log

/-!
# Parameter sets

The hash functions and parameter sets of LMS and HSS: the LM-OTS and LMS types of RFC 8554
(SHA-256, `n = m = 32`) and of RFC 9858 and NIST SP 800-208 (SHA-256/192, SHAKE256/256 and
SHAKE256/192), each with its IANA type code. The derived LM-OTS sizes `p` and `ls` are computed
from `n` and `w` by RFC 8554 Appendix B and proved equal to the tables (`OtsType.table`).
-/

@[expose] public section

namespace LMS

/-- The four hash functions: SHA-256, SHA-256/192 (SHA-256 truncated to 24 bytes),
SHAKE256/256 and SHAKE256/192 (the first 32 or 24 bytes of SHAKE256). -/
inductive HashFn
  | sha256
  | sha256_192
  | shake256_256
  | shake256_192
  deriving DecidableEq, Repr

/-- The output length `n` (or `m`) of the hash function in bytes. -/
def HashFn.outBytes : HashFn → Nat
  | .sha256 => 32
  | .sha256_192 => 24
  | .shake256_256 => 32
  | .shake256_192 => 24

/-- An LM-OTS parameter set: its name, IANA type code, hash function and Winternitz width
`w ∈ {1, 2, 4, 8}`. -/
structure OtsType where
  /-- The name, as in RFC 8554 and RFC 9858 (`LMOTS_SHA256_N32_W8`). -/
  name : String
  /-- The IANA type code (`u32str` in keys and signatures). -/
  code : Nat
  /-- The hash function. -/
  hash : HashFn
  /-- The Winternitz width in bits. -/
  w : Nat
  deriving DecidableEq, Repr

namespace OtsType

variable (t : OtsType)

/-- The hash output length `n` in bytes. -/
def n : Nat := t.hash.outBytes

/-- The number of `w`-bit digits of the hash: `u = ⌈8n / w⌉`. -/
def u : Nat := (8 * t.n + t.w - 1) / t.w

/-- The number of `w`-bit digits of the checksum:
`v = ⌈(⌊log₂((2^w - 1) · u)⌋ + 1) / w⌉`. -/
def v : Nat := (Nat.log 2 ((2 ^ t.w - 1) * t.u) + 1 + t.w - 1) / t.w

/-- The left shift of the checksum: `ls = 16 - v · w`. -/
def ls : Nat := 16 - t.v * t.w

/-- The number of chains, and of `n`-byte elements of a signature: `p = u + v`. -/
def p : Nat := t.u + t.v

/-- The signature length: `4 + n · (p + 1)` bytes (type, `C`, `y[0..p-1]`). -/
def signatureBytes : Nat := 4 + t.n * (t.p + 1)

end OtsType

/-- An LMS parameter set: its name, IANA type code, hash function and tree height `h`. -/
structure LmsType where
  /-- The name, as in RFC 8554 and RFC 9858 (`LMS_SHA256_M32_H10`). -/
  name : String
  /-- The IANA type code. -/
  code : Nat
  /-- The hash function. -/
  hash : HashFn
  /-- The height of the Merkle tree. -/
  h : Nat
  deriving DecidableEq, Repr

namespace LmsType

variable (t : LmsType)

/-- The hash output length `m` in bytes. -/
def m : Nat := t.hash.outBytes

/-- The public-key length: `4 + 4 + 16 + m` bytes (types, `I`, `T[1]`). -/
def publicKeyBytes : Nat := 24 + t.m

/-- The signature length with LM-OTS type `ots`:
`4 + (4 + n · (p + 1)) + 4 + h · m` bytes. -/
def signatureBytes (ots : OtsType) : Nat := 4 + ots.signatureBytes + 4 + t.h * t.m

end LmsType

/-- The sixteen LM-OTS types: codes 1–4 (RFC 8554 Table 1) and 5–16 (RFC 9858 Table 1). -/
def otsTypes : List OtsType := [
  ⟨"LMOTS_SHA256_N32_W1", 1, .sha256, 1⟩,
  ⟨"LMOTS_SHA256_N32_W2", 2, .sha256, 2⟩,
  ⟨"LMOTS_SHA256_N32_W4", 3, .sha256, 4⟩,
  ⟨"LMOTS_SHA256_N32_W8", 4, .sha256, 8⟩,
  ⟨"LMOTS_SHA256_N24_W1", 5, .sha256_192, 1⟩,
  ⟨"LMOTS_SHA256_N24_W2", 6, .sha256_192, 2⟩,
  ⟨"LMOTS_SHA256_N24_W4", 7, .sha256_192, 4⟩,
  ⟨"LMOTS_SHA256_N24_W8", 8, .sha256_192, 8⟩,
  ⟨"LMOTS_SHAKE_N32_W1", 9, .shake256_256, 1⟩,
  ⟨"LMOTS_SHAKE_N32_W2", 10, .shake256_256, 2⟩,
  ⟨"LMOTS_SHAKE_N32_W4", 11, .shake256_256, 4⟩,
  ⟨"LMOTS_SHAKE_N32_W8", 12, .shake256_256, 8⟩,
  ⟨"LMOTS_SHAKE_N24_W1", 13, .shake256_192, 1⟩,
  ⟨"LMOTS_SHAKE_N24_W2", 14, .shake256_192, 2⟩,
  ⟨"LMOTS_SHAKE_N24_W4", 15, .shake256_192, 4⟩,
  ⟨"LMOTS_SHAKE_N24_W8", 16, .shake256_192, 8⟩]

/-- The twenty LMS types: codes 5–9 (RFC 8554 Table 2) and 10–24 (RFC 9858 Table 2). -/
def lmsTypes : List LmsType := [
  ⟨"LMS_SHA256_M32_H5", 5, .sha256, 5⟩,
  ⟨"LMS_SHA256_M32_H10", 6, .sha256, 10⟩,
  ⟨"LMS_SHA256_M32_H15", 7, .sha256, 15⟩,
  ⟨"LMS_SHA256_M32_H20", 8, .sha256, 20⟩,
  ⟨"LMS_SHA256_M32_H25", 9, .sha256, 25⟩,
  ⟨"LMS_SHA256_M24_H5", 10, .sha256_192, 5⟩,
  ⟨"LMS_SHA256_M24_H10", 11, .sha256_192, 10⟩,
  ⟨"LMS_SHA256_M24_H15", 12, .sha256_192, 15⟩,
  ⟨"LMS_SHA256_M24_H20", 13, .sha256_192, 20⟩,
  ⟨"LMS_SHA256_M24_H25", 14, .sha256_192, 25⟩,
  ⟨"LMS_SHAKE_M32_H5", 15, .shake256_256, 5⟩,
  ⟨"LMS_SHAKE_M32_H10", 16, .shake256_256, 10⟩,
  ⟨"LMS_SHAKE_M32_H15", 17, .shake256_256, 15⟩,
  ⟨"LMS_SHAKE_M32_H20", 18, .shake256_256, 20⟩,
  ⟨"LMS_SHAKE_M32_H25", 19, .shake256_256, 25⟩,
  ⟨"LMS_SHAKE_M24_H5", 20, .shake256_192, 5⟩,
  ⟨"LMS_SHAKE_M24_H10", 21, .shake256_192, 10⟩,
  ⟨"LMS_SHAKE_M24_H15", 22, .shake256_192, 15⟩,
  ⟨"LMS_SHAKE_M24_H20", 23, .shake256_192, 20⟩,
  ⟨"LMS_SHAKE_M24_H25", 24, .shake256_192, 25⟩]

/-- The LM-OTS type with a code. -/
def OtsType.ofCode? (code : Nat) : Option OtsType := otsTypes.find? (·.code == code)

/-- The LMS type with a code. -/
def LmsType.ofCode? (code : Nat) : Option LmsType := lmsTypes.find? (·.code == code)

/-- The LM-OTS type with a name. -/
def OtsType.ofName? (name : String) : Option OtsType := otsTypes.find? (·.name == name)

/-- The LMS type with a name. -/
def LmsType.ofName? (name : String) : Option LmsType := lmsTypes.find? (·.name == name)

/-- The derived sizes agree with RFC 8554 Table 1 and RFC 9858 Table 1: code, `n`, `w`, `p`,
`ls`. -/
theorem OtsType.table :
    otsTypes.map (fun t => (t.code, t.n, t.w, t.p, t.ls)) =
      [(1, 32, 1, 265, 7), (2, 32, 2, 133, 6), (3, 32, 4, 67, 4), (4, 32, 8, 34, 0),
       (5, 24, 1, 200, 8), (6, 24, 2, 101, 6), (7, 24, 4, 51, 4), (8, 24, 8, 26, 0),
       (9, 32, 1, 265, 7), (10, 32, 2, 133, 6), (11, 32, 4, 67, 4), (12, 32, 8, 34, 0),
       (13, 24, 1, 200, 8), (14, 24, 2, 101, 6), (15, 24, 4, 51, 4), (16, 24, 8, 26, 0)] := by
  decide

/-- The LMS types agree with RFC 8554 Table 2 and RFC 9858 Table 2: code, `m`, `h`. -/
theorem LmsType.table :
    lmsTypes.map (fun t => (t.code, t.m, t.h)) =
      [(5, 32, 5), (6, 32, 10), (7, 32, 15), (8, 32, 20), (9, 32, 25),
       (10, 24, 5), (11, 24, 10), (12, 24, 15), (13, 24, 20), (14, 24, 25),
       (15, 32, 5), (16, 32, 10), (17, 32, 15), (18, 32, 20), (19, 32, 25),
       (20, 24, 5), (21, 24, 10), (22, 24, 15), (23, 24, 20), (24, 24, 25)] := by
  decide

end LMS
