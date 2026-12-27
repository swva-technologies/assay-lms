/-
Copyright (c) 2026 swva-technologies. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import LMS.Ots

/-!
# LMS

The Leighton–Micali signature of RFC 8554 § 5 on byte arrays: the Merkle tree of the `2^h`
LM-OTS public keys (Algorithm 5), the public key, signing at leaf `q` (with the authentication
path of Appendix D) and verification (Algorithms 6 and 6a).
-/

@[expose] public section

namespace LMS

/-- The domain separator of a leaf hash, `D_LEAF = 0x8282`. -/
def dLeaf : Nat := 0x8282

/-- The domain separator of an interior-node hash, `D_INTR = 0x8383`. -/
def dIntr : Nat := 0x8383

namespace LmsType

variable (t : LmsType)

/-- The hash of leaf node `r = 2^h + q` from the leaf's LM-OTS public key hash `K`. -/
def leafHash (ident : ByteArray) (r : Nat) (k : ByteArray) : ByteArray :=
  t.hash.digest (concatBytes [ident, u32str r, u16str dLeaf, k])

/-- The hash of interior node `r` from its children. -/
def interiorHash (ident : ByteArray) (r : Nat) (left right : ByteArray) : ByteArray :=
  t.hash.digest (concatBytes [ident, u32str r, u16str dIntr, left, right])

/-- The leaf hashes `T[2^h + q]`, `q < 2^h`, from the LM-OTS public keys of the private keys of
`SEED` (Appendix A). -/
def leaves (ots : OtsType) (ident seed : ByteArray) : Array ByteArray :=
  Array.ofFn (n := 2 ^ t.h) fun q =>
    t.leafHash ident (2 ^ t.h + q.val) (ots.publicK ident q (ots.privateKey ident seed q))

/-- The level above level `lv` of the tree: node `j` hashes nodes `2j` and `2j + 1` of `cur`,
under its node number `2^(h - lv - 1) + j`. -/
def levelUp (ident : ByteArray) (lv : Nat) (cur : Array ByteArray) : Array ByteArray :=
  Array.ofFn (n := cur.size / 2) fun j =>
    t.interiorHash ident (2 ^ (t.h - lv - 1) + j.val) cur[2 * j.val]! cur[2 * j.val + 1]!

/-- The levels `lv, lv + 1, ..., lv + k` of the tree, from level `lv`. -/
def levelsFrom (lt : LmsType) (ident : ByteArray) (lv : Nat) (cur : Array ByteArray) :
    Nat → List (Array ByteArray)
  | 0 => [cur]
  | k + 1 => cur :: lt.levelsFrom ident (lv + 1) (lt.levelUp ident lv cur) k

/-- The tree, level by level from the leaves (level 0) to the root (level `h`); level `lv`
holds the nodes `T[2^(h - lv) + j]`, `j < 2^(h - lv)` (Algorithm 5). -/
def tree (ots : OtsType) (ident seed : ByteArray) : List (Array ByteArray) :=
  t.levelsFrom ident 0 (t.leaves ots ident seed) t.h

/-- The root `T[1]` of a tree. -/
def root (levels : List (Array ByteArray)) : ByteArray := levels[t.h]![0]!

/-- The public key `u32str(type) || u32str(otstype) || I || T[1]`. -/
def publicKey (ots : OtsType) (ident root : ByteArray) : ByteArray :=
  concatBytes [u32str t.code, u32str ots.code, ident, root]

/-- The authentication path of leaf `q` (Appendix D): at each level `lv < h`, the sibling of the
node above the leaf, node `⌊q / 2^lv⌋ xor 1` of that level. -/
def path (levels : List (Array ByteArray)) (q : Nat) : List ByteArray :=
  (List.range t.h).map fun lv => levels[lv]![(q / 2 ^ lv) ^^^ 1]!

/-- Signing at leaf `q` with randomizer `C`, given the tree: `u32str(q) || lmots_signature ||
u32str(type) || path[0] || ... || path[h-1]`. -/
def sign (ots : OtsType) (ident seed : ByteArray) (levels : List (Array ByteArray))
    (q : Nat) (c message : ByteArray) : ByteArray :=
  concatBytes ([u32str q, ots.sign ident q (ots.privateKey ident seed q) c message,
    u32str t.code] ++ t.path levels q)

/-- Climbing from the leaf node `r` with value `tmp` along `path` (Algorithm 6a, step 3). -/
def climb (ident : ByteArray) : Nat → ByteArray → List ByteArray → ByteArray
  | _, tmp, [] => tmp
  | r, tmp, sib :: rest =>
    let parent := r / 2
    let tmp' := if r % 2 = 1 then t.interiorHash ident parent sib tmp
      else t.interiorHash ident parent tmp sib
    climb ident parent tmp' rest

end LmsType

/-- A parsed LMS public key: its types, identifier `I` and root `T[1]`. -/
structure LmsPublicKey where
  /-- The LMS type. -/
  lms : LmsType
  /-- The LM-OTS type. -/
  ots : OtsType
  /-- The identifier `I` (16 bytes). -/
  ident : ByteArray
  /-- The root `T[1]`. -/
  root : ByteArray

/-- Parse an LMS public key: known types and exactly `24 + m` bytes. -/
def LmsPublicKey.parse? (pk : ByteArray) : Option LmsPublicKey := do
  let lms ← LmsType.ofCode? (← readU32 pk 0)
  let ots ← OtsType.ofCode? (← readU32 pk 4)
  if pk.size ≠ lms.publicKeyBytes then none
  some ⟨lms, ots, pk.extract 8 24, pk.extract 24 pk.size⟩

/-- The root candidate of a signature (Algorithm 6a): `none` when the signature's length, leaf
index or types do not match the public key. -/
def LmsPublicKey.candidate (pk : LmsPublicKey) (message sig : ByteArray) : Option ByteArray := do
  let q ← readU32 sig 0
  let otsCode ← readU32 sig 4
  if otsCode ≠ pk.ots.code then none
  let otsEnd := 4 + pk.ots.signatureBytes
  let lmsCode ← readU32 sig otsEnd
  if lmsCode ≠ pk.lms.code then none
  if q ≥ 2 ^ pk.lms.h then none
  if sig.size ≠ pk.lms.signatureBytes pk.ots then none
  let kc ← pk.ots.candidate pk.ident q (sig.extract 4 otsEnd) message
  let m := pk.lms.m
  let path := (List.range pk.lms.h).map fun i =>
    sig.extract (otsEnd + 4 + m * i) (otsEnd + 4 + m * (i + 1))
  let r := 2 ^ pk.lms.h + q
  some (pk.lms.climb pk.ident r (pk.lms.leafHash pk.ident r kc) path)

/-- LMS verification (Algorithm 6): the public key parses and the root candidate equals the
root. -/
def lmsVerify (pk message sig : ByteArray) : Bool :=
  match LmsPublicKey.parse? pk with
  | none => false
  | some key => match key.candidate message sig with
    | some root => root == key.root
    | none => false

end LMS
