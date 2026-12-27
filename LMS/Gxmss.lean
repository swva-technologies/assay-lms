/-
Copyright (c) 2026 swva-technologies. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import LMS.Tree
public import LMS.Checksum
public import HashSig.GXMSS.PRFDerivedScheme
public import VCVio.CryptoFoundations.IncomparableEncoding.Winternitz

/-!
# LMS as generalized XMSS

An LMS parameter set with its LM-OTS parameter set is an instance of VCVio's generalized XMSS
(`GXMSS`, Constructions 1–3 of ePrint 2025/055) with secret material derived from one keyed
function (`GXMSS.PRFDerived`). This file gives the instance; `LMS.GxmssBytes` proves that the
byte functions that reproduce the test vectors compute it.

* The tweakable hash (`hashInstance`) is LMS's hash on the four input forms of RFC 8554: a
  Winternitz chain step `H(I || u32str(q) || u16str(i) || u8str(j) || tmp)`, the leaf hash
  `H(I || u32str(r) || u16str(D_LEAF) || K)` of the public-key hash
  `K = H(I || u32str(q) || u16str(D_PBLC) || y[0] || ... || y[p-1])`, and the interior hash
  `H(I || u32str(r) || u16str(D_INTR) || left || right)`, with `r` the node number of the tree
  address. The public parameter is the identifier `I`.
* The encoding (`encoding`) is VCVio's Winternitz encoding of the message hash
  `H(I || u32str(q) || u16str(D_MESG) || C || message)`. VCVio writes the checksum digits low
  first and LMS high first, so chain label `i` of the generalized scheme is chain
  `chainOrder i` of LMS, which reverses the checksum chains.
* The keyed function (`prf`) has key `(I, SEED)`. It returns `I` at the public-parameter query,
  the private element `x_q[i] = H(I || u32str(q) || u16str(i) || u8str(0xff) || SEED)` of
  RFC 8554 Appendix A at a chain-start query, and the randomizer
  `C = H(I || u32str(q) || u16str(0xfffd) || u8str(0xff) || SEED)` at a retry query. The
  randomizer does not depend on the message: each leaf signs once, so in the synchronized
  experiment, where every epoch is signed at most once, each retry query of the scheme is the
  only one at its epoch.

Byte strings of a fixed length are `Vector UInt8 k`.
-/

@[expose] public section

namespace LMS.Gxmss

open IncomparableEncoding

/-- A byte string of length `k` as a byte array. -/
def toBytes {k : Nat} (x : Vector UInt8 k) : ByteArray := ⟨x.toArray⟩

/-- The first `k` bytes of a byte array, padded with zeros. -/
def ofBytes (k : Nat) (b : ByteArray) : Vector UInt8 k := Vector.ofFn fun i => b.get! i

/-- The identifier `I`, the public parameter. -/
abbrev Ident := Vector UInt8 16

/-- A hash value of the LMS parameter set: `m` bytes. -/
abbrev Hash (lms : LmsType) := Vector UInt8 lms.m

/-- The number of chains: the `u` digits of the message hash and VCVio's checksum width. -/
abbrev width (ots : OtsType) : Nat := ots.u + Winternitz.checksumWidth ots.u ots.w

/-- The tweaks: a chain step (leaf `q`, LMS chain `i`, position `j`) or a tree address (level
`z`, counted from the leaves, and index `t` within the level). -/
inductive Tweak where
  /-- Position `j` of LMS chain `i` of leaf `q`. -/
  | chain (q i j : Nat)
  /-- Node `t` of level `z`. -/
  | node (z t : Nat)
  deriving DecidableEq

/-- The inputs: a chain value, a pair of children, or the chain ends in LMS order. -/
inductive Input (H : Type) where
  /-- A chain value. -/
  | digest (x : H)
  /-- The left and right children of a node. -/
  | pair (left right : H)
  /-- The chain ends `y[0], ..., y[p-1]` of a leaf. -/
  | ends (ys : List H)
  deriving DecidableEq

/-- The public-key hash `K = H(I || u32str(q) || u16str(D_PBLC) || y[0] || ... || y[p-1])`. -/
def publicHash (t : OtsType) (ident : ByteArray) (q : Nat) (ends : List ByteArray) :
    ByteArray :=
  t.hash.digest (concatBytes ([ident, u32str q, u16str dPblc] ++ ends))

variable (lms : LmsType) (ots : OtsType)

/-- LMS's hash on the tweaks and inputs; any other combination hashes to zero (no address of
the scheme uses it). -/
def hashEval (ident : Ident) : Tweak → Input (Hash lms) → Hash lms
  | .chain q i j, .digest y => ofBytes lms.m (ots.chainStep (toBytes ident) q i j (toBytes y))
  | .node 0 t, .ends ys => ofBytes lms.m (lms.leafHash (toBytes ident) (2 ^ lms.h + t)
      (publicHash ots (toBytes ident) t (ys.map toBytes)))
  | .node (z + 1) t, .pair l r => ofBytes lms.m
      (lms.interiorHash (toBytes ident) (2 ^ (lms.h - (z + 1)) + t) (toBytes l) (toBytes r))
  | _, _ => Vector.replicate lms.m 0

/-- The first 16 bytes of a response: the identifier. -/
def identOf (r : Hash lms) : Ident := Vector.ofFn fun i => r.toArray.getD i 0

/-- The identifier padded with zeros to a response. -/
def padIdent (ident : Ident) : Hash lms := Vector.ofFn fun i => ident.toArray.getD i 0

/-- The public parameter's sampler: the first 16 bytes of a uniform `m`-byte string. -/
noncomputable def identGen : ProbComp Ident := identOf lms <$> ($ᵗ Hash lms)

/-- LMS's tweakable hash. -/
noncomputable def thf : TweakableHash Ident Tweak (Input (Hash lms)) (Hash lms) where
  seedGen := identGen lms
  eval := hashEval lms ots

/-- The chain ends of a leaf, listed in LMS order. -/
def endsInput (ys : Fin (width ots) → Hash lms) : Input (Hash lms) :=
  .ends (List.ofFn fun k => ys (chainOrder _ _ k))

theorem endsInput_injective : Function.Injective (endsInput lms ots) := by
  intro xs ys h
  simp only [endsInput, Input.ends.injEq] at h
  have h' := List.ofFn_injective h
  funext k
  simpa using congrFun h' (chainOrder _ _ k)

/-- LMS as a hash instance of generalized XMSS, with height `h`, Winternitz width `w`, and
`width ots` chains. -/
noncomputable def hashInstance :
    GXMSS.HashInstance Ident Tweak (Input (Hash lms)) (Hash lms) lms.h ots.w (width ots) where
  thf := thf lms ots
  digestInput := ⟨.digest, fun _ _ h => Input.digest.inj h⟩
  pairInput := ⟨fun p => .pair p.1 p.2, by
    rintro ⟨a, b⟩ ⟨c, d⟩ h
    simp only [Input.pair.injEq] at h
    simp [h.1, h.2]⟩
  vectorInput := ⟨endsInput lms ots, endsInput_injective lms ots⟩
  chainTweak := ⟨fun c => .chain c.1 (chainOrder _ _ c.2.1) c.2.2, by
    rintro ⟨e, i, j⟩ ⟨e', i', j'⟩ h
    simp only [Tweak.chain.injEq] at h
    obtain ⟨h1, h2, h3⟩ := h
    have : i = i' := (chainOrder _ _).injective (Fin.ext h2)
    subst this
    simp [Fin.ext h1, Fin.ext h3]⟩
  treeTweak := ⟨fun a => .node a.1 a.2, by
    rintro ⟨z, t⟩ ⟨z', t'⟩ h
    simp only [Tweak.node.injEq] at h
    simp [Fin.ext h.1, Fin.ext h.2]⟩
  chain_ne_tree := by intro c t; simp

/-- The message hash's digits: the `u` digits of
`Q = H(I || u32str(q) || u16str(D_MESG) || C || message)`. -/
def messageDigits (ident : Ident) (q : Fin (2 ^ lms.h)) (input : ByteArray × Hash lms) :
    Codeword ots.u (2 ^ ots.w) :=
  ots.payload (ots.messageHash (toBytes ident) q (toBytes input.2) input.1)

/-- The Winternitz parameters of LMS: the message hash, tweaked by the leaf. -/
noncomputable def winternitz :
    Winternitz.Parameters Ident ByteArray (Hash lms) (Fin (2 ^ lms.h)) (Fin (2 ^ lms.h))
      ots.u ots.w where
  thf := ⟨identGen lms, messageDigits lms ots⟩
  epochToTweak := id

/-- LMS's encoding: VCVio's Winternitz encoding of the message hash. -/
noncomputable def encoding :
    IncomparableEncoding Ident ByteArray (Hash lms) (Fin (2 ^ lms.h)) (width ots) (2 ^ ots.w) :=
  Winternitz.encoding (winternitz lms ots)

/-- The secret key `(I, SEED)`. -/
abbrev Key := Ident × Hash lms

/-- The keyed function of the key `(I, SEED)`: `I` (padded), the private elements
`x_q[i]` of Appendix A, and the randomizers `C`. -/
def prfEval (key : Key lms) :
    GXMSS.PRFDerived.Query Ident ByteArray lms.h (width ots) → Hash lms
  | .publicSeed => padIdent lms key.1
  | .start pp q i => ofBytes lms.m
      (ots.privateElement (toBytes pp) (toBytes key.2) q (chainOrder _ _ i))
  | .retry pp q _ _ => ofBytes lms.m (ots.randomizer (toBytes pp) (toBytes key.2) q)

/-- The keyed function, with a uniform key. -/
noncomputable def prf :
    PRFScheme (Key lms) (GXMSS.PRFDerived.Query Ident ByteArray lms.h (width ots)) (Hash lms) where
  keygen := $ᵗ Key lms
  eval := prfEval lms ots

/-- A response read as the identifier, a chain start or a randomizer. -/
def interpretation : GXMSS.PRFDerived.Interpretation Ident (Hash lms) (Hash lms) (Hash lms) where
  publicParameter := identOf lms
  chainStart := id
  retryRandomizer := id

/-- LMS with one leaf per epoch, as PRF-derived generalized XMSS with one signing attempt. -/
noncomputable def scheme :=
  GXMSS.PRFDerived.scheme (hashInstance lms ots) (encoding lms ots) (prf lms ots)
    (interpretation lms) 1

end LMS.Gxmss
