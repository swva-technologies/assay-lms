/-
Copyright (c) 2026 swva-technologies. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import LMS.Tree

/-!
# HSS

The hierarchical signature system of RFC 8554 § 6 on byte arrays: the public key
`u32str(L) || pub[0]`, signing with the private keys of every level (Algorithm 8, given the
leaf index and randomizer each level signs with), and verification (Algorithm 10).
-/

@[expose] public section

namespace LMS

/-- The length of the LMS signature at the start of `sig`, read from its LM-OTS and LMS type
codes; `none` when either is unknown. -/
def lmsSignatureLength? (sig : ByteArray) : Option Nat := do
  let ots ← OtsType.ofCode? (← readU32 sig 4)
  let lms ← LmsType.ofCode? (← readU32 sig (4 + ots.signatureBytes))
  some (lms.signatureBytes ots)

/-- The length of the LMS public key at the start of `pk`, from its LMS type code. -/
def lmsPublicKeyLength? (pk : ByteArray) : Option Nat := do
  let lms ← LmsType.ofCode? (← readU32 pk 0)
  some lms.publicKeyBytes

/-- Split an HSS signature body into `count` pairs (LMS signature, next public key) and the
final LMS signature, which must end exactly at the end of `sig`. -/
def splitHss (sig : ByteArray) : Nat → Nat → Option (List (ByteArray × ByteArray) × ByteArray)
  | 0, off => do
    let len ← lmsSignatureLength? (sig.extract off sig.size)
    if off + len ≠ sig.size then none
    some ([], sig.extract off sig.size)
  | count + 1, off => do
    let sigLen ← lmsSignatureLength? (sig.extract off sig.size)
    let pkOff := off + sigLen
    let pkLen ← lmsPublicKeyLength? (sig.extract pkOff sig.size)
    if pkOff + pkLen > sig.size then none
    let (rest, last) ← splitHss sig count (pkOff + pkLen)
    some ((sig.extract off pkOff, sig.extract pkOff (pkOff + pkLen)) :: rest, last)

/-- One step of HSS verification: the current public key verifies the next level's public
key, which becomes the current one. -/
def hssStep (acc : Option ByteArray) (pair : ByteArray × ByteArray) : Option ByteArray :=
  acc.bind fun key => if lmsVerify key pair.2 pair.1 then some pair.2 else none

/-- HSS verification (Algorithm 10): `L` is one to eight and `Nspk + 1` must equal it; each LMS
signature verifies the next level's public key under the current one, and the last verifies
the message. -/
def hssVerify (pk message sig : ByteArray) : Bool :=
  match readU32 pk 0, readU32 sig 0 with
  | some levels, some nspk =>
    if levels > 8 ∨ nspk + 1 ≠ levels then false
    else match splitHss sig nspk 4 with
      | none => false
      | some (pairs, last) =>
        match pairs.foldl hssStep (some (pk.extract 4 pk.size)) with
        | some key => lmsVerify key message last
        | none => false
  | _, _ => false

/-- One level of an HSS private key, with the leaf it signs at: the types, identifier `I`,
`SEED` (Appendix A) and the leaf index `q`. The leaf's randomizer is `OtsType.randomizer`. -/
structure HssLevel where
  /-- The LMS type. -/
  lms : LmsType
  /-- The LM-OTS type. -/
  ots : OtsType
  /-- The identifier `I`. -/
  ident : ByteArray
  /-- The seed of the private key. -/
  seed : ByteArray
  /-- The leaf this level signs with. -/
  q : Nat

/-- The LMS public key of a level, computed from its tree. -/
def HssLevel.publicKey (lv : HssLevel) (levels : List (Array ByteArray)) : ByteArray :=
  lv.lms.publicKey lv.ots lv.ident (lv.lms.root levels)

/-- The HSS public key of a chain of levels: `u32str(L) || pub[0]`. -/
def hssPublicKey (levels : List HssLevel) : ByteArray :=
  match levels with
  | [] => ByteArray.empty
  | top :: _ => u32str levels.length ++ top.publicKey (top.lms.tree top.ots top.ident top.seed)

/-- The LMS signature of a level, at its leaf `q`, with the randomizer derived from its seed. -/
def HssLevel.signLeaf (lv : HssLevel) (levels : List (Array ByteArray)) (message : ByteArray) :
    ByteArray :=
  lv.lms.sign lv.ots lv.ident lv.seed levels lv.q (lv.ots.randomizer lv.ident lv.seed lv.q) message

/-- The parts of an HSS signature after `u32str(L - 1)`, from each level with its tree:
`sig[i] || pub[i + 1]` for every level but the last, which signs the message. -/
def hssBody : List (HssLevel × List (Array ByteArray)) → ByteArray → List ByteArray
  | [], _ => []
  | [(lv, levels)], message => [lv.signLeaf levels message]
  | (lv, levels) :: (next, nextLevels) :: rest, message =>
    let pub := next.publicKey nextLevels
    (lv.signLeaf levels pub ++ pub) :: hssBody ((next, nextLevels) :: rest) message

/-- HSS signing (Algorithm 8): `u32str(L - 1) || sig[0] || pub[1] || ... || sig[L-1]`, where
level `i < L - 1` signs the public key of level `i + 1` and the last level signs the message. -/
def hssSign (levels : List HssLevel) (message : ByteArray) : ByteArray :=
  concatBytes (u32str (levels.length - 1) ::
    hssBody (levels.map fun lv => (lv, lv.lms.tree lv.ots lv.ident lv.seed)) message)

end LMS
