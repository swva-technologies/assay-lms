/-
Copyright (c) 2026 swva-technologies. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import LMS.Hash
public import VCVio.Algorithms.IndexedChain.Basic

/-!
# LM-OTS

The Leighton–Micali one-time signature of RFC 8554 § 4 on byte arrays: the digits `coef` and
the checksum `Cksm` (Algorithm 2), the Winternitz chain (VCVio's `IndexedChain.chain`, whose
step at position `j` hashes `I || u32str(q) || u16str(i) || u8str(j) || tmp`), the pseudorandom
private key of Appendix A, the public key (Algorithm 1), signing (Algorithm 3) and the public-key
candidate of a signature (Algorithm 4b).
-/

@[expose] public section

namespace LMS

open VCVio.Algorithms.IndexedChain

/-- The domain separator of the public-key hash, `D_PBLC = 0x8080`. -/
def dPblc : Nat := 0x8080

/-- The domain separator of the message hash, `D_MESG = 0x8181`. -/
def dMesg : Nat := 0x8181

namespace OtsType

variable (t : OtsType)

/-- `coef(S, i, w)`: the `i`-th `w`-bit digit of `S`, most significant first. -/
def coef (s : ByteArray) (i : Nat) : Nat :=
  let byte := (s.get! (i * t.w / 8)).toNat
  byte / 2 ^ (8 - (t.w * (i % (8 / t.w)) + t.w)) % 2 ^ t.w

/-- `Cksm(S)`: the sum of `2^w - 1 - coef(S, i, w)` over the `8n / w` digits of `S`, shifted
left by `ls`, as two bytes. -/
def cksm (s : ByteArray) : ByteArray :=
  let sum := ((List.range (8 * t.n / t.w)).map fun i => 2 ^ t.w - 1 - t.coef s i).sum
  u16str (sum * 2 ^ t.ls)

/-- The `p` digits that set the chain lengths: those of `Q || Cksm(Q)`. -/
def digits (q : ByteArray) : List Nat :=
  let qc := q ++ t.cksm q
  (List.range t.p).map (t.coef qc)

/-- One step of chain `i` of leaf `q` under identifier `I`: the hash at position `j`. -/
def chainStep (ident : ByteArray) (q i : Nat) (j : Nat) (value : ByteArray) : ByteArray :=
  t.hash.digest (ident ++ u32str q ++ u16str i ++ u8str j ++ value)

/-- The `i`-th private element of leaf `q` (RFC 8554 Appendix A):
`H(I || u32str(q) || u16str(i) || u8str(0xff) || SEED)`. -/
def privateElement (ident seed : ByteArray) (q i : Nat) : ByteArray :=
  t.hash.digest (ident ++ u32str q ++ u16str i ++ u8str 0xff ++ seed)

/-- The randomizer `C` of leaf `q`: `H(I || u32str(q) || u16str(0xfffd) || u8str(0xff) || SEED)`.
RFC 8554 lets the signer choose `C`; this derivation, from the same seed as the private key, is
the one that produces every RFC 8554 and RFC 9858 test vector (`docs/DEVELOPMENT.md`). -/
def randomizer (ident seed : ByteArray) (q : Nat) : ByteArray :=
  t.hash.digest (ident ++ u32str q ++ u16str 0xfffd ++ u8str 0xff ++ seed)

/-- The private key of leaf `q`: its `p` elements. -/
def privateKey (ident seed : ByteArray) (q : Nat) : List ByteArray :=
  (List.range t.p).map (t.privateElement ident seed q)

/-- The public key hash `K` (Algorithm 1) of the private key `x`: every chain run to its end,
`2^w - 1` steps, then `H(I || u32str(q) || u16str(D_PBLC) || y[0] || ... || y[p-1])`. -/
def publicK (ident : ByteArray) (q : Nat) (x : List ByteArray) : ByteArray :=
  let ends := x.zipIdx.map fun (xi, i) => chain (t.chainStep ident q i) 0 (2 ^ t.w - 1) xi
  t.hash.digest (concatBytes ([ident, u32str q, u16str dPblc] ++ ends))

/-- The message hash `Q = H(I || u32str(q) || u16str(D_MESG) || C || message)`. -/
def messageHash (ident : ByteArray) (q : Nat) (c message : ByteArray) : ByteArray :=
  t.hash.digest (concatBytes [ident, u32str q, u16str dMesg, c, message])

/-- Signing (Algorithm 3) with private key `x` and randomizer `C`: chain `i` run for its digit
`a_i` steps; the signature is `u32str(type) || C || y[0] || ... || y[p-1]`. -/
def sign (ident : ByteArray) (q : Nat) (x : List ByteArray) (c message : ByteArray) :
    ByteArray :=
  let a := t.digits (t.messageHash ident q c message)
  let ys := (x.zip a).zipIdx.map fun ((xi, ai), i) => chain (t.chainStep ident q i) 0 ai xi
  concatBytes ([u32str t.code, c] ++ ys)

/-- The public-key candidate of a signature (Algorithm 4b): `none` for a signature of the wrong
length or type; otherwise chain `i` run from `y[i]` at position `a_i` for the remaining
`2^w - 1 - a_i` steps, hashed as in `publicK`. -/
def candidate (ident : ByteArray) (q : Nat) (sig message : ByteArray) : Option ByteArray :=
  if sig.size ≠ t.signatureBytes then none
  else if readU32 sig 0 ≠ some t.code then none
  else
    let c := sig.extract 4 (4 + t.n)
    let ys := (List.range t.p).map fun i => sig.extract (4 + t.n * (i + 1)) (4 + t.n * (i + 2))
    let a := t.digits (t.messageHash ident q c message)
    let ends := (ys.zip a).zipIdx.map fun ((yi, ai), i) =>
      chain (t.chainStep ident q i) ai (2 ^ t.w - 1 - ai) yi
    some (t.hash.digest (concatBytes ([ident, u32str q, u16str dPblc] ++ ends)))

end OtsType

end LMS
