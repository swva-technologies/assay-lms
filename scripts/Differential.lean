/-
  assay-lms - LMS and HSS on the Assay library
  MIT License; see LICENSE.
-/

import Assay.Kat.Differential
import LMS

/-!
# Differential tests against a C implementation

Runs the executable HSS functions (`LMS.hssSign`, `LMS.hssVerify`, the tree of `LMS.LmsType`)
beside cisco/hash-sigs, an implementation of RFC 8554, through Assay's differential runner
(`Assay.Kat.Differential`), on fresh random inputs: the keys and signatures must be byte-equal,
and verification must give the C implementation's verdict on the honest signature and on
modified inputs. This complements the official vectors (`scripts/Vectors.lean`), which fix the
outputs on the RFCs' and NIST's inputs. cisco/hash-sigs implements the SHA-256 types with
32-byte hashes only, so those are the types exercised here, in several HSS configurations.

The C side is `differential/lms_nist_api.c`, which presents the implementation through the
NIST signature API that Assay's driver serves; `scripts/build_reference.sh` fetches the
implementation at a pinned commit and builds, per configuration, the driver under
AddressSanitizer and UBSan into `.lake/reference/`. Both sides do the same with the test's
48-byte seed, through the stream `SHA-256(seed || u32str(0)) || SHA-256(seed || u32str(1))`:

* key generation draws `SEED || I` (48 bytes) of the top level; the public key is
  `u32str(L) || pub[0]`, the secret key the implementation's private key: the count
  (8 bytes, zero), the parameter set compressed to one byte `lm << 4 | ots` per level and
  `0xff` up to eight bytes, then `SEED || I`;
* signing draws 8 bytes, big-endian, modulo the number `2^(h_0 + ... + h_{L-1})` of signatures
  as the count, and signs with each level at its leaf in the count's mixed-radix digits; the
  levels below the top have the `SEED` and `I` that the implementation derives from their
  parent, its `SEED`, `I` and leaf `q`: `H(I || u32str(q) || u16str(j) || u8str(0xff) || SEED)`
  with `j = 0xfffe` for the child's `SEED` and `j = 0xffff` for its `I` (the first 16 bytes),
  the derivation of RFC 8554 Appendix A with indices the RFC leaves free.

Besides the runner's modified inputs, each case checks HSS-specific ones: a wrong `Nspk`, a
public key declaring another number of levels, nine levels declared on both sides, and another
LM-OTS type code in the public key.

`DIFF_CASES` (default 10), `DIFF_TAMPER` (default 8), `DIFF_SEED`, `DIFF_MAX_MLEN` and
`DIFF_FILES` (configuration names such as `HSS-H5W8-H5W8`) bound the run.
-/

open Assay.Kat LMS

namespace LmsDifferential

/-- An HSS configuration: its name and the LMS and LM-OTS type codes of its levels, from the
top. -/
structure Config where
  /-- The name, as `scripts/build_reference.sh` names its driver. -/
  name : String
  /-- The type codes of the levels: `(LMS, LM-OTS)`. -/
  codes : List (Nat × Nat)

/-- The configurations, as `scripts/build_reference.sh` builds them. -/
def configs : List Config :=
  [⟨"HSS-H5W1", [(5, 1)]⟩, ⟨"HSS-H5W8", [(5, 4)]⟩, ⟨"HSS-H10W2", [(6, 2)]⟩,
   ⟨"HSS-H5W8-H5W8", [(5, 4), (5, 4)]⟩, ⟨"HSS-H10W4-H5W8", [(6, 3), (5, 4)]⟩,
   ⟨"HSS-H5W2-H5W4-H5W1", [(5, 2), (5, 3), (5, 1)]⟩,
   ⟨"HSS-8xH5W1", List.replicate 8 (5, 1)⟩]

/-- The types of a configuration's levels, the top one apart; `none` if a code is unknown or
there is no level. -/
def Config.types (c : Config) : Option ((LmsType × OtsType) × List (LmsType × OtsType)) := do
  let types ← c.codes.mapM fun (l, o) => do pure (← LmsType.ofCode? l, ← OtsType.ofCode? o)
  match types with
  | top :: rest => some (top, rest)
  | [] => none

/-- The random bytes of one case: `SHA-256(seed || u32str(0)) || SHA-256(seed || u32str(1))`. -/
def stream : Harness.RandomBytes :=
  .ofExpansion fun seed =>
    HashFn.sha256.digest (seed ++ u32str 0) ++ HashFn.sha256.digest (seed ++ u32str 1)

/-- The parameter set of the implementation's private key: one byte `lm << 4 | ots` per
level, then `0xff` up to eight bytes. -/
def compressedParams (c : Config) : ByteArray :=
  ⟨(c.codes.map fun (l, o) => (l * 16 + o).toUInt8).toArray ++
    Array.replicate (8 - c.codes.length) 0xff⟩

/-- The implementation's derivation of a child level's `(SEED, I)` from its parent's `SEED`,
`I` and leaf `q` (RFC 8554 Appendix A's hash with `j = 0xfffe` and `0xffff`). -/
def childSeedIdent (seed ident : ByteArray) (q : Nat) : ByteArray × ByteArray :=
  let derive (j : Nat) :=
    HashFn.sha256.digest (ident ++ u32str q ++ u16str j ++ u8str 0xff ++ seed)
  (derive 0xfffe, (derive 0xffff).extract 0 16)

/-- The leaves of the levels at a count: its digits in the mixed radix of the heights, the
last level's the lowest. -/
def leaves (types : List (LmsType × OtsType)) (count : Nat) : List Nat :=
  (types.foldr (fun t (acc : List Nat × Nat) =>
    ((acc.2 % 2 ^ t.1.h) :: acc.1, acc.2 / 2 ^ t.1.h)) ([], count)).1

/-- The levels of the key `SEED || I` at a count, each with its derived `SEED`, `I` and its
leaf. -/
def levelsAt (types : List (LmsType × OtsType)) (master : ByteArray) (count : Nat) :
    List HssLevel :=
  let rec go : List (LmsType × OtsType) → List Nat → ByteArray → ByteArray → List HssLevel
    | t :: ts, q :: qs, seed, ident =>
      let (seed', ident') := childSeedIdent seed ident q
      ⟨t.1, t.2, ident, seed, q⟩ :: go ts qs seed' ident'
    | _, _, _, _ => []
  go types (leaves types count) (master.extract 0 32) (master.extract 32 48)

/-- The big-endian number of a byte string. -/
def bigEndian (b : ByteArray) : Nat := b.foldl (fun acc x => acc * 256 + x.toNat) 0

/-- A configuration as the differential runner sees it. It has no `.rsp` file: the official
data of LMS and HSS are the RFC and ACVP vectors. -/
def scheme (c : Config) (top : LmsType × OtsType) (rest : List (LmsType × OtsType)) :
    SignatureScheme :=
  let types := top :: rest
  let totalHeight := (types.map (·.1.h)).sum
  let sigBytes := 4 + (types.map fun t => t.1.signatureBytes t.2).sum +
    ((types.drop 1).map (·.1.publicKeyBytes)).sum
  { name := c.name
    rspFile := ""
    publicKeyBytes := 4 + top.1.publicKeyBytes
    secretKeyBytes := 64
    signatureLength := .fixed sigBytes
    randomness := stream
    keygen := fun rng =>
      let (master, rng) := stream.draw rng 48
      let seed := master.extract 0 32
      let ident := master.extract 32 48
      let pub := top.1.publicKey top.2 ident (top.1.root (top.1.tree top.2 ident seed))
      some ((u32str types.length ++ pub,
        ByteArray.mk (Array.replicate 8 0) ++ compressedParams c ++ master), rng)
    sign := fun sk msg rng =>
      let (draw, _) := stream.draw rng 8
      let count := bigEndian draw % 2 ^ totalHeight
      some (hssSign (levelsAt types (sk.extract 16 64) count) msg)
    verify := fun pk msg sig => hssVerify pk msg sig
    rejectionCases := fun pk msg sig =>
      let rest (b : ByteArray) := b.extract 4 b.size
      [⟨"Nspk one more than L - 1", pk, msg, u32str types.length ++ rest sig⟩,
       ⟨"the public key declaring L + 1 levels", u32str (types.length + 1) ++ rest pk, msg,
         sig⟩,
       ⟨"nine levels declared in both", u32str 9 ++ rest pk, msg, u32str 8 ++ rest sig⟩,
       ⟨"the top LM-OTS type code in the public key changed",
         pk.extract 0 8 ++ u32str (top.2.code % 4 + 1) ++ pk.extract 12 pk.size, msg, sig⟩] }

/-- The driver of a configuration, as `scripts/build_reference.sh` names it. -/
def driver (c : Config) : String :=
  s!".lake/reference/{c.name}"

end LmsDifferential

open LmsDifferential in
/-- Compare every selected configuration with the C implementation; any disagreement raises an
error. -/
def main : IO Unit := do
  let cfg ← Differential.Config.fromEnv
  for c in configs do
    if c.types.isNone then throw (IO.userError s!"{c.name}: unknown type codes {c.codes}")
  Differential.run cfg <| configs.filterMap fun c => c.types.map fun (top, rest) =>
    (scheme c top rest, Differential.Reference.ofProcess c.name (driver c))
