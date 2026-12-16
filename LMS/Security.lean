/-
Copyright (c) 2026 swva-technologies. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import LMS.GxmssBytes
public import Assay.SyncEncoding
public import HashSig.GXMSS.Security.PRFDerivedUnforgeability

/-!
# Strong unforgeability of LMS

The executable LMS functions on byte strings, as a synchronized (stateful) signature scheme
with one epoch per leaf: key generation draws `(I, SEED)` and computes the public key of
RFC 8554 § 5.3, signing at leaf `q` is `LmsType.sign` with the randomizer `C` that `SEED`
derives, and verification at leaf `q` is `lmsVerify` on a signature whose leaf index is `q`.

`byteScheme_strongUnforgeableAdvantage_le` bounds the strong unforgeability advantage of every
adversary that makes at most `qs` signing queries by VCVio's bound for PRF-derived generalized
XMSS (`GXMSS.PRFDerived.Unforgeability.strongUnforgeabilityBound`) on the instance of
`LMS.Gxmss.scheme`, for the adversary that `Assay.SyncEncoding.reduce` builds: the PRF advantage
of a named reduction against `(I, SEED)` and the tweakable-hash and encoding terms of the
generalized scheme. The bound is conditional: it is small only if those named reductions have
small advantage.

Fixing the epoch of a forgery to its leaf index loses nothing: the signer embeds the leaf index
in every signature, so a pair `(message, signature)` that the signer produced at some leaf was
produced at the leaf it names.
-/

@[expose] public section

namespace LMS.Gxmss

open OracleComp OracleSpec SyncSignatureAlg IncomparableEncoding

variable {lms : LmsType} {ots : OtsType}

variable (lms ots) in
/-- LMS on byte strings, with one epoch per leaf. -/
noncomputable def byteScheme :
    SyncSignatureAlg ProbComp ByteArray ByteArray (Key lms) ByteArray (Fin (2 ^ lms.h)) where
  keygen := (fun key => (publicKeyOf lms ots key, key)) <$> ($ᵗ Key lms)
  sign key q message := pure (some (signatureOf lms ots key q message))
  verify pk q message sig := lmsVerify pk message sig && readU32 sig 0 == some q.val

/-- Every LM-OTS type of the tables has a chain width of at least one bit. -/
theorem Compatible.w_pos (hc : Compatible lms ots) : 0 < ots.w := by
  rcases OtsType.w_cases hc.ots_mem with h | h | h | h <;> omega

/-- Every LM-OTS type of the tables has a digit. -/
theorem Compatible.u_pos (hc : Compatible lms ots) : 0 < ots.u := by
  have hmul := OtsType.u_mul_w hc.ots_mem
  have hn : 0 < ots.n := by
    simp only [OtsType.n]; cases ots.hash <;> simp [HashFn.outBytes]
  exact Nat.pos_of_ne_zero fun hu => by rw [hu, Nat.zero_mul] at hmul; omega

/-- The generalized scheme of LMS has at least one chain. -/
theorem Compatible.width_pos (hc : Compatible lms ots) : 0 < width ots := by
  have := hc.u_pos; simp only [width]; omega

/-- LMS's Winternitz encoding has two distinct codewords. -/
theorem Compatible.exists_two_codewords (hc : Compatible lms ots) :
    ∃ x y : Codeword (width ots) (2 ^ ots.w),
      x ∈ (encoding lms ots).code ∧ y ∈ (encoding lms ots).code ∧ x ≠ y :=
  Winternitz.exists_two_mem_checksumWordCode hc.u_pos hc.w_pos

/-- Key generation of the byte scheme is the generalized scheme's, with the public key
encoded. -/
theorem byteScheme_keygen (hc : Compatible lms ots) :
    (byteScheme lms ots).keygen = (fun keys => (encodePublicKey lms ots keys.1, keys.2)) <$>
      (scheme lms ots).keygen := by
  simp only [byteScheme, scheme, GXMSS.PRFDerived.scheme, prf, bind_pure_comp, Functor.map_map]
  congr 1
  funext key
  rw [publicKeyOf_eq hc key, GXMSS.PRFDerived.keys_snd]

/-- Signing in the byte scheme is the generalized scheme's, with the signature encoded. -/
theorem byteScheme_sign (hc : Compatible lms ots) (key : Key lms) (q : Fin (2 ^ lms.h))
    (message : ByteArray) :
    (byteScheme lms ots).sign key q message =
      Option.map (encodeSignature lms ots q) <$> (scheme lms ots).sign key q message := by
  simp only [byteScheme, scheme, GXMSS.PRFDerived.scheme, GXMSS.PRFDerived.sign, prf, map_pure]
  rw [run_output_eq hc]

/-- A signature that the byte scheme accepts encodes one that the generalized scheme accepts. -/
theorem byteScheme_verify (hc : Compatible lms ots) (pk : GXMSS.PublicKey Ident (Hash lms))
    (q : Fin (2 ^ lms.h)) (message raw : ByteArray)
    (hv : (byteScheme lms ots).verify (encodePublicKey lms ots pk) q message raw = true) :
    raw = encodeSignature lms ots q (readSignature lms ots raw) ∧
      (scheme lms ots).verify pk q message (readSignature lms ots raw) = true := by
  simp only [byteScheme, Bool.and_eq_true, beq_iff_eq] at hv
  exact verify_of_lmsVerify hc pk q message raw hv.1 hv.2

/-- **Strong unforgeability of LMS.** For an LMS type and an LM-OTS type of the tables with the
same hash, the strong unforgeability advantage of an adversary against the executable LMS
functions with at most `qs` signing queries is at most VCVio's bound for PRF-derived
generalized XMSS on the adversary that `Assay.SyncEncoding.reduce` builds: the PRF advantage of
a named reduction against `(I, SEED)` plus the generalized scheme's tweakable-hash and encoding
terms. -/
theorem byteScheme_strongUnforgeableAdvantage_le (hc : Compatible lms ots) (qs : ℕ)
    (adv : UnforgeableAdversary unifSpec ByteArray (Fin (2 ^ lms.h)) ByteArray ByteArray)
    (hqueries : SigningQueryBound qs adv) :
    (byteScheme lms ots).strongUnforgeableAdvantage ProbCompRuntime.probComp adv ≤
      GXMSS.PRFDerived.Unforgeability.strongUnforgeabilityBound (hashInstance lms ots)
        (encoding lms ots) (prf lms ots) (interpretation lms) 1 qs hc.width_pos hc.w_pos
        (Assay.SyncEncoding.reduce (encodePublicKey lms ots) (encodeSignature lms ots)
          (fun _ raw => readSignature lms ots raw) adv) := by
  refine (Assay.SyncEncoding.strongUnforgeableAdvantage_le_reduce (scheme lms ots)
    (byteScheme lms ots) (encodePublicKey lms ots) (encodeSignature lms ots)
    (fun _ raw => readSignature lms ots raw) (byteScheme_keygen hc) (byteScheme_sign hc)
    (byteScheme_verify hc) _ adv).trans ?_
  exact GXMSS.PRFDerived.Unforgeability.strong_unforgeability_reduction_bound
    (hashInstance lms ots) (encoding lms ots) (prf lms ots) (interpretation lms) 1 qs
    hc.width_pos hc.w_pos ((encoding lms ots).noMaximumOutput_of_two_codewords hc.exists_two_codewords) _
    (Assay.SyncEncoding.signingQueryBound_reduce _ _ _ adv hqueries) rfl (by simp [
      GXMSS.PRFDerived.Unforgeability.ChainStartSamplingLaw, interpretation])
    (by simp [GXMSS.PRFDerived.Unforgeability.RetrySamplingLaw, interpretation])

end LMS.Gxmss
