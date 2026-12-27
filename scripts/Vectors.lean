/-
Copyright (c) 2026 swva-technologies. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Assay.Kat.Acvp
import LMS

/-!
# Official test vectors

`lake exe vectors` checks the model against every official LMS/HSS test vector, fetched into
`kat/` by `scripts/fetch_vectors.sh`, on `Assay.Kat.Acvp`'s runner:

* **RFC 8554 Appendix F and RFC 9858 Appendix A** (extracted from the RFC text into ACVP's JSON
  layout by `scripts/extract_rfc_vectors.py`): HSS verification accepts each signature; where
  the RFC gives the private key, the public key from `SEED` and `I` is the RFC's, and signing
  at each level's leaf (read from the RFC's signature), with the randomizer derived from `SEED`
  (`OtsType.randomizer`), gives the RFC's signature. A level of height above `LMS_FULL_TREE_MAX_HEIGHT` (default 15) is checked on its
  LM-OTS signature only, since its tree is too large to build here.
* **ACVP LMS keyGen**: the public key from `SEED` and `I` is the record's.
* **ACVP LMS sigGen** (revisions 1.0 and SP800-208): the record's signature verifies under the
  record's public key. The records carry no private key.
* **ACVP LMS sigVer** (revisions 1.0 and SP800-208): verification returns the record's verdict.

`ACVP_TESTS`, `ACVP_FIRST` and `ACVP_SETS` (LMS type names) bound the run.
-/

open Assay.Kat LMS

namespace Vectors

/-- The record's LMS and LM-OTS types, from `lmsMode` and `lmOtsMode`. -/
def types (t : Acvp.Test) : IO (LmsType × OtsType) := do
  let lmsName ← t.str "lmsMode"
  let otsName ← t.str "lmOtsMode"
  let some lms := LmsType.ofName? lmsName
    | throw (IO.userError s!"{t.label}: unknown LMS type {lmsName}")
  let some ots := OtsType.ofName? otsName
    | throw (IO.userError s!"{t.label}: unknown LM-OTS type {otsName}")
  pure (lms, ots)

/-- ACVP keyGen: the public key of the tree from the record's `SEED` and `I`. -/
def keyGen (t : Acvp.Test) : IO Unit := do
  let (lms, ots) ← types t
  let ident ← t.bytes "i"
  let levels := lms.tree ots ident (← t.bytes "seed")
  Acvp.check (lms.publicKey ots ident (lms.root levels) == (← t.bytes "publicKey"))
    s!"{t.label}: public key mismatch"

/-- ACVP sigGen: the record's signature verifies. -/
def sigGen (t : Acvp.Test) : IO Unit := do
  Acvp.check (lmsVerify (← t.bytes "publicKey") (← t.bytes "message") (← t.bytes "signature"))
    s!"{t.label}: signature does not verify"

/-- ACVP sigVer: the record's verdict. -/
def sigVer (t : Acvp.Test) : IO Unit := do
  let ok := lmsVerify (← t.bytes "publicKey") (← t.bytes "message") (← t.bytes "signature")
  Acvp.check (ok == (← t.bool "testPassed"))
    s!"{t.label}: verification returned {ok} ({← t.str "reason"})"

/-- The LMS type name of the top level of an HSS public key, for counting. -/
def hssParamSet (t : Acvp.Test) : IO String := do
  let pk ← t.bytes "publicKey"
  match (readU32 pk 4).bind LmsType.ofCode?, (readU32 pk 8).bind OtsType.ofCode? with
  | some lms, some ots => pure s!"{lms.name}/{ots.name}"
  | _, _ => throw (IO.userError s!"{t.label}: unknown types in the public key")

/-- The levels of an HSS signature: each level's LMS signature, read from `sig`. -/
def levelSignatures (sig : ByteArray) : Option (List ByteArray) := do
  let nspk ← readU32 sig 0
  let (pairs, last) ← splitHss sig nspk 4
  some (pairs.map (·.1) ++ [last])

/-- The largest tree height built in full (`LMS_FULL_TREE_MAX_HEIGHT`, default 15). -/
def fullTreeMaxHeight : IO Nat := Acvp.envCount "LMS_FULL_TREE_MAX_HEIGHT" 15

/-- An RFC test case: HSS verification, and, with the private key, key generation and signing.
A level's types come from the public key that precedes its signature, its leaf index `q` from
its signature. -/
def rfcCase (t : Acvp.Test) : IO Unit := do
  let pk ← t.bytes "publicKey"
  let message ← t.bytes "message"
  let sig ← t.bytes "signature"
  Acvp.check (hssVerify pk message sig) s!"{t.label}: HSS signature does not verify"
  unless t.has "seeds" do return
  let seeds ← (← t.get (Array String) "seeds").mapM fun s => IO.ofExcept (Hex.ofHex s)
  let idents ← (← t.get (Array String) "idents").mapM fun s => IO.ofExcept (Hex.ofHex s)
  let some sigs := levelSignatures sig | throw (IO.userError s!"{t.label}: HSS signature parse")
  let some (pairs, _) := splitHss sig (sigs.length - 1) 4
    | throw (IO.userError s!"{t.label}: HSS signature parse")
  let pubs := pk.extract 4 pk.size :: pairs.map (·.2)
  Acvp.check (seeds.size == sigs.length && idents.size == sigs.length)
    s!"{t.label}: {seeds.size} seeds for {sigs.length} levels"
  let maxH ← fullTreeMaxHeight
  let mut levels : List HssLevel := []
  let mut full := true
  for ((lsig, lpk), i) in (sigs.zip pubs).zipIdx do
    let some key := LmsPublicKey.parse? lpk | throw (IO.userError s!"{t.label}: level {i} key")
    let some q := readU32 lsig 0 | throw (IO.userError s!"{t.label}: level {i} q")
    let c := key.ots.randomizer idents[i]! seeds[i]! q
    levels := levels ++ [⟨key.lms, key.ots, idents[i]!, seeds[i]!, q⟩]
    if key.lms.h > maxH then
      full := false
      -- The LM-OTS signature alone: `u32str(q) || lmots_signature`.
      let x := key.ots.privateKey idents[i]! seeds[i]! q
      let msg := if i + 1 < sigs.length then pubs[i + 1]! else message
      Acvp.check (key.ots.sign idents[i]! q x c msg == lsig.extract 4 (4 + key.ots.signatureBytes))
        s!"{t.label}: level {i} LM-OTS signature mismatch"
  if full then
    Acvp.check (hssPublicKey levels == pk) s!"{t.label}: public key mismatch"
    Acvp.check (hssSign levels message == sig) s!"{t.label}: signature mismatch"

/-- RFC 8554 § 6 allows one to eight levels. No official vector has more, so this builds
chains of `LMS_SHA256_M32_H5` / `LMOTS_SHA256_N32_W1` levels: one and eight levels verify, nine
are rejected. -/
def levelBound : IO Unit := do
  let some lms := LmsType.ofName? "LMS_SHA256_M32_H5" | throw (IO.userError "no LMS type")
  let some ots := OtsType.ofName? "LMOTS_SHA256_N32_W1" | throw (IO.userError "no LM-OTS type")
  let message := "eight levels at most".toUTF8
  for count in [1, 8, 9] do
    let levels : List HssLevel := (List.range count).map fun i =>
      ⟨lms, ots, ⟨Array.replicate 16 i.toUInt8⟩, ⟨Array.replicate 32 (i + 64).toUInt8⟩, i⟩
    let ok := hssVerify (hssPublicKey levels) message (hssSign levels message)
    Acvp.check (ok == decide (count ≤ 8)) s!"HSS with {count} levels: verification returned {ok}"
  IO.println "HSS level bound: 1 and 8 levels verify, 9 are rejected"

/-- The vector sets: ACVP's five LMS sets and the two RFCs' test cases. -/
def checks : List Acvp.Check :=
  let acvp (file mode revision : String) (n : Nat) (run : Acvp.Test → IO Unit) : Acvp.Check :=
    { file, algorithm := "LMS", mode, revision, expectedTests := n
      paramSet := fun t => return s!"{← t.str "lmsMode"}/{← t.str "lmOtsMode"}", run }
  let rfc (number : String) (n : Nat) : Acvp.Check :=
    { file := s!"HSS-RFC{number}", algorithm := "HSS", mode := "sigGen"
      revision := s!"RFC{number}", expectedTests := n, paramSet := hssParamSet, run := rfcCase }
  [rfc "8554" 2, rfc "9858" 4,
   acvp "LMS-keyGen-1.0" "keyGen" "1.0" 9 keyGen,
   acvp "LMS-sigGen-1.0" "sigGen" "1.0" 20 sigGen,
   acvp "LMS-sigGen-SP800-208" "sigGen" "SP800-208" 42 sigGen,
   acvp "LMS-sigVer-1.0" "sigVer" "1.0" 8 sigVer,
   acvp "LMS-sigVer-SP800-208" "sigVer" "SP800-208" 8 sigVer]

end Vectors

def main : IO Unit := do
  Vectors.levelBound
  Acvp.run (← Acvp.Config.fromEnv { dir := "kat" }) Vectors.checks
