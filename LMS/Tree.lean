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

/-- The tree `T`, as an array indexed by node number (entry 0 unused): the leaves
`T[2^h + q]` from the LM-OTS public keys of the private keys of `SEED` (Appendix A), and the
interior nodes from their children. -/
def tree (ots : OtsType) (ident seed : ByteArray) : Array ByteArray := Id.run do
  let leaves := 2 ^ t.h
  let mut nodes : Array ByteArray := Array.replicate (2 * leaves) ByteArray.empty
  for q in [0:leaves] do
    let k := ots.publicK ident q (ots.privateKey ident seed q)
    nodes := nodes.set! (leaves + q) (t.leafHash ident (leaves + q) k)
  for i in [1:leaves] do
    let r := leaves - i
    nodes := nodes.set! r (t.interiorHash ident r nodes[2 * r]! nodes[2 * r + 1]!)
  return nodes

/-- The public key `u32str(type) || u32str(otstype) || I || T[1]`. -/
def publicKey (ots : OtsType) (ident root : ByteArray) : ByteArray :=
  concatBytes [u32str t.code, u32str ots.code, ident, root]

/-- The authentication path of leaf `q`: the siblings of the nodes from the leaf to the root's
children, `T[⌊(2^h + q) / 2^i⌋ xor 1]` for `i < h`. -/
def path (nodes : Array ByteArray) (q : Nat) : List ByteArray :=
  (List.range t.h).map fun i => nodes[((2 ^ t.h + q) / 2 ^ i) ^^^ 1]!

/-- Signing at leaf `q` with randomizer `C`, given the tree: `u32str(q) || lmots_signature ||
u32str(type) || path[0] || ... || path[h-1]`. -/
def sign (ots : OtsType) (ident seed : ByteArray) (nodes : Array ByteArray) (q : Nat)
    (c message : ByteArray) : ByteArray :=
  concatBytes ([u32str q, ots.sign ident q (ots.privateKey ident seed q) c message,
    u32str t.code] ++ t.path nodes q)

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
