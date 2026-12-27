/-
Copyright (c) 2026 swva-technologies. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import LMS.Security
public import LMS.Hss
public import Assay.SyncHierarchy

/-!
# Strong unforgeability of HSS

HSS (RFC 8554 § 6) as nested two-level schemes of `Assay.SyncHierarchy`: the LMS key of the top
level certifies, at each of its leaves, the public key of the next level's key, which is derived
from its own uniform seed. One level on top of a byte scheme `inner` is `levelScheme`: the
two-level scheme of `byteScheme` over `inner`, with the signature `sig || pub || rest` split back
by the LMS type codes it carries (`splitLevel`).

`levelScheme_strongUnforgeableAdvantage_le` bounds one level by the LMS bound at the top, with
one signing query per leaf, plus the bound of `inner` at each leaf of the top tree.
`bodyScheme` nests the levels for a list of types, with a seed per leaf of every level (`Seed`)
and an epoch that names a leaf of every level (`Epoch`), and
`bodyScheme_strongUnforgeableAdvantage_le` bounds it by `hssBound`, recursively.

`hssScheme` is HSS on the executable functions: the public key `u32str(L) || pub[0]`, `hssSign`
with every level at the epoch's leaf, and `hssVerify` on a signature whose LMS signatures carry
those leaves (the synchronized model fixes the epoch of a forgery; the signature names it).
`hssScheme_strongUnforgeableAdvantage_le` bounds it by `hssBound` for one to eight levels:
`hssSign` is `u32str(L - 1)` followed by the body's signature (`concatBytes_hssBody`), and a
signature that `hssVerify` accepts is one that the body accepts
(`bodyScheme_verify_of_splitHss`). The bound is conditional, like LMS's: it is small only if the
named reductions of every level have small advantage.
-/

@[expose] public section

namespace LMS.Gxmss

open OracleComp OracleSpec SyncSignatureAlg IncomparableEncoding

/-- Split `sig || pub || rest` into its parts: the LMS signature and public key at the front have
the lengths their type codes give; `none` when a code is unknown or the parts do not fit. -/
def splitLevel (raw : ByteArray) : Option (ByteArray × ByteArray × ByteArray) := do
  let sigLen ← lmsSignatureLength? raw
  let pkLen ← lmsPublicKeyLength? (raw.extract sigLen raw.size)
  if sigLen + pkLen ≤ raw.size then
    some (raw.extract 0 sigLen, raw.extract sigLen (sigLen + pkLen),
      raw.extract (sigLen + pkLen) raw.size)
  else none

/-- The bytes of a level: the LMS signature, the next public key and the rest. -/
def joinLevel {E : Type} (_e : E) (parts : ByteArray × ByteArray × ByteArray) : ByteArray :=
  parts.1 ++ parts.2.1 ++ parts.2.2

/-- The parts of a level, empty when `splitLevel` fails. -/
def readLevel {E : Type} (_e : E) (raw : ByteArray) : ByteArray × ByteArray × ByteArray :=
  (splitLevel raw).getD (ByteArray.empty, ByteArray.empty, ByteArray.empty)

/-- The parts that `splitLevel` finds make up the whole signature. -/
theorem joinLevel_of_splitLevel {E : Type} (e : E) {raw : ByteArray}
    {parts : ByteArray × ByteArray × ByteArray} (h : splitLevel raw = some parts) :
    joinLevel e parts = raw := by
  -- Three consecutive slices of `raw` that end at its size.
  simp only [splitLevel, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨sigLen, -, pkLen, -, h⟩ := h
  split_ifs at h with hle
  cases h
  simp only [joinLevel, ByteArray.extract_append_extract]
  rw [Nat.min_eq_left (Nat.zero_le _), Nat.max_eq_right (by omega),
    ByteArray.extract_append_extract, Nat.min_eq_left (Nat.zero_le _),
    Nat.max_eq_right hle, ByteArray.extract_zero_size]

section level

variable {lms : LmsType} {ots : OtsType} {SK E R : Type} [SampleableType R]

variable (lms ots) in
/-- The two-level scheme of LMS over `inner`, with structured signatures. -/
noncomputable abbrev levelComposite
    (inner : SyncSignatureAlg ProbComp ByteArray ByteArray SK ByteArray E)
    (innerKey : R → ByteArray × SK) :=
  Assay.SyncHierarchy.scheme (byteScheme lms ots) (signatureOf lms ots) inner innerKey

variable (lms ots) in
/-- One HSS level on top of `inner`: the two-level scheme of LMS over `inner` with the signature
`sig || pub || rest`. -/
noncomputable def levelScheme
    (inner : SyncSignatureAlg ProbComp ByteArray ByteArray SK ByteArray E)
    (innerKey : R → ByteArray × SK) :
    SyncSignatureAlg ProbComp ByteArray ByteArray (Key lms × (Fin (2 ^ lms.h) → R)) ByteArray
      (Fin (2 ^ lms.h) × E) where
  keygen := (levelComposite lms ots inner innerKey).keygen
  sign sk e message := Option.map (joinLevel e) <$>
    (levelComposite lms ots inner innerKey).sign sk e message
  verify pk e message raw := match splitLevel raw with
    | some parts => (levelComposite lms ots inner innerKey).verify pk e message parts
    | none => false

/-- The adversary against `levelComposite` that an adversary against `levelScheme` gives: it joins
the parts of each answer and splits its forgery. -/
noncomputable abbrev levelReduce
    (adv : UnforgeableAdversary unifSpec ByteArray (Fin (2 ^ lms.h) × E) ByteArray ByteArray) :
    UnforgeableAdversary unifSpec ByteArray (Fin (2 ^ lms.h) × E) ByteArray
      (ByteArray × ByteArray × ByteArray) :=
  Assay.SyncEncoding.reduce id joinLevel readLevel adv

/-- **One HSS level.** With LMS on top of a byte scheme `inner` whose keys are derived from
uniform seeds, the strong unforgeability advantage of an adversary against `levelScheme` is at
most the LMS bound (`byteScheme_strongUnforgeableAdvantage_le`) for the outer reduction of
`Assay.SyncHierarchy`, which signs each leaf once, plus, at each leaf `guess` of the top tree,
the advantage of the inner reduction at `guess` against `inner`. -/
theorem levelScheme_strongUnforgeableAdvantage_le [DecidableEq E] (hc : Compatible lms ots)
    (inner : SyncSignatureAlg ProbComp ByteArray ByteArray SK ByteArray E)
    (innerKey : R → ByteArray × SK) (hkey : inner.keygen = innerKey <$> ($ᵗ R))
    (adv : UnforgeableAdversary unifSpec ByteArray (Fin (2 ^ lms.h) × E) ByteArray ByteArray) :
    (levelScheme lms ots inner innerKey).strongUnforgeableAdvantage ProbCompRuntime.probComp
        adv ≤
      GXMSS.PRFDerived.Unforgeability.strongUnforgeabilityBound (hashInstance lms ots)
          (encoding lms ots) (prf lms ots) (interpretation lms) 1 (2 ^ lms.h) hc.width_pos
          hc.w_pos
          (Assay.SyncEncoding.reduce (encodePublicKey lms ots) (encodeSignature lms ots)
            (fun _ raw => readSignature lms ots raw)
            (Assay.SyncHierarchy.outerReduction inner innerKey (levelReduce adv))) +
        ∑ guess, inner.strongUnforgeableAdvantage ProbCompRuntime.probComp
          (Assay.SyncHierarchy.innerReduction (byteScheme lms ots) (signatureOf lms ots) inner
            innerKey guess (levelReduce adv)) := by
  -- The byte level encodes the two-level scheme (`Assay.SyncEncoding`, the parts that
  -- `splitLevel` finds make up the signature); the two-level bound of `Assay.SyncHierarchy`
  -- splits it into LMS, with one signing query per leaf, and `inner` at each leaf.
  refine (Assay.SyncEncoding.strongUnforgeableAdvantage_le_reduce
    (levelComposite lms ots inner innerKey) (levelScheme lms ots inner innerKey) id joinLevel
    readLevel (by simp [levelScheme]) (fun _ _ _ => rfl) ?_ _ adv).trans ?_
  · intro pk e message raw hv
    simp only [levelScheme] at hv
    split at hv
    · next parts hsplit =>
      simp only [readLevel, hsplit, Option.getD_some]
      exact ⟨(joinLevel_of_splitLevel e hsplit).symm, hv⟩
    · exact absurd hv Bool.false_ne_true
  refine (Assay.SyncHierarchy.strongUnforgeableAdvantage_le (byteScheme lms ots)
    (signatureOf lms ots) inner innerKey (fun _ _ _ => rfl) hkey _).trans ?_
  refine add_le_add ?_ le_rfl
  have hq := Assay.SyncHierarchy.signingQueryBound_outerReduction inner innerKey (levelReduce adv)
  simp only [Fintype.card_fin] at hq
  exact byteScheme_strongUnforgeableAdvantage_le hc _ _ hq

end level

/-! ## Every level -/

/-- The seed of an HSS key with types `top` on top of `rest`: the LMS key `(I, SEED)` of the top
level and, at each of its leaves, the seed of the levels below. -/
def Seed : LmsType × OtsType → List (LmsType × OtsType) → Type
  | top, [] => Key top.1
  | top, next :: rest => Key top.1 × (Fin (2 ^ top.1.h) → Seed next rest)

/-- The epochs of an HSS key: one leaf per level. -/
def Epoch : LmsType × OtsType → List (LmsType × OtsType) → Type
  | top, [] => Fin (2 ^ top.1.h)
  | top, next :: rest => Fin (2 ^ top.1.h) × Epoch next rest

/-- Uniform seeds: a uniform top key and independent uniform seeds below each leaf. -/
noncomputable instance instSampleableTypeSeed :
    (top : LmsType × OtsType) → (rest : List (LmsType × OtsType)) →
      SampleableType (Seed top rest)
  | top, [] => inferInstanceAs (SampleableType (Key top.1))
  | top, next :: rest =>
    letI := instSampleableTypeSeed next rest
    inferInstanceAs (SampleableType (Key top.1 × (Fin (2 ^ top.1.h) → Seed next rest)))

/-- Epochs have decidable equality. -/
instance instDecidableEqEpoch :
    (top : LmsType × OtsType) → (rest : List (LmsType × OtsType)) →
      DecidableEq (Epoch top rest)
  | top, [] => inferInstanceAs (DecidableEq (Fin (2 ^ top.1.h)))
  | top, next :: rest =>
    letI := instDecidableEqEpoch next rest
    inferInstanceAs (DecidableEq (Fin (2 ^ top.1.h) × Epoch next rest))

/-- The LMS key `(I, SEED)` of the top level of a seed. -/
def topKey : (top : LmsType × OtsType) → (rest : List (LmsType × OtsType)) → Seed top rest →
    Key top.1
  | _, [] => fun key => key
  | _, _ :: _ => fun seed => seed.1

/-- The leaf of the top level of an epoch. -/
def topEpoch : (top : LmsType × OtsType) → (rest : List (LmsType × OtsType)) →
    Epoch top rest → Fin (2 ^ top.1.h)
  | _, [] => fun q => q
  | _, _ :: _ => fun e => e.1

/-- The public key of a seed, the LMS public key of its top level, and the seed as secret key. -/
def bodyKey (top : LmsType × OtsType) (rest : List (LmsType × OtsType)) (seed : Seed top rest) :
    ByteArray × Seed top rest :=
  (publicKeyOf top.1 top.2 (topKey top rest seed), seed)

/-- The signature body of HSS with types `top` on top of `rest`: LMS alone for one level,
`levelScheme` of the top level over the levels below otherwise. -/
noncomputable def bodyScheme : (top : LmsType × OtsType) → (rest : List (LmsType × OtsType)) →
    SyncSignatureAlg ProbComp ByteArray ByteArray (Seed top rest) ByteArray (Epoch top rest)
  | top, [] => byteScheme top.1 top.2
  | top, next :: rest => levelScheme top.1 top.2 (bodyScheme next rest) (bodyKey next rest)

/-- The key pair of the body is derived from a uniform seed by `bodyKey`. -/
theorem bodyScheme_keygen : (top : LmsType × OtsType) → (rest : List (LmsType × OtsType)) →
    (bodyScheme top rest).keygen = bodyKey top rest <$> ($ᵗ (Seed top rest))
  | _, [] => rfl
  | top, next :: rest =>
    Assay.SyncHierarchy.keygen_scheme_eq_map (byteScheme top.1 top.2) (signatureOf top.1 top.2)
      (bodyScheme next rest) (bodyKey next rest) (fun key => (publicKeyOf top.1 top.2 key, key))
      rfl

/-- Every level's types are those of the tables, with the same hash. -/
def AllCompatible : LmsType × OtsType → List (LmsType × OtsType) → Prop
  | top, [] => Compatible top.1 top.2
  | top, next :: rest => Compatible top.1 top.2 ∧ AllCompatible next rest

/-- The top level of compatible levels is compatible. -/
theorem AllCompatible.top {top : LmsType × OtsType} :
    {rest : List (LmsType × OtsType)} → AllCompatible top rest → Compatible top.1 top.2
  | [], h => h
  | _ :: _, h => h.1

/-- The bound on HSS with types `top` on top of `rest` against an adversary with at most `qs`
signing queries: the LMS bound of `byteScheme_strongUnforgeableAdvantage_le` for one level;
otherwise the LMS bound of the top level, with one signing query per leaf, plus, at each leaf
`guess` of the top tree, the bound of the levels below against the inner reduction at `guess`. -/
noncomputable def hssBound (qs : ℕ) : (top : LmsType × OtsType) →
    (rest : List (LmsType × OtsType)) → AllCompatible top rest →
    UnforgeableAdversary unifSpec ByteArray (Epoch top rest) ByteArray ByteArray → ENNReal
  | top, [], hc, adv =>
    GXMSS.PRFDerived.Unforgeability.strongUnforgeabilityBound (hashInstance top.1 top.2)
      (encoding top.1 top.2) (prf top.1 top.2) (interpretation top.1) 1 qs hc.width_pos hc.w_pos
      (Assay.SyncEncoding.reduce (encodePublicKey top.1 top.2) (encodeSignature top.1 top.2)
        (fun _ raw => readSignature top.1 top.2 raw) adv)
  | top, next :: rest, hc, adv =>
    GXMSS.PRFDerived.Unforgeability.strongUnforgeabilityBound (hashInstance top.1 top.2)
        (encoding top.1 top.2) (prf top.1 top.2) (interpretation top.1) 1 (2 ^ top.1.h)
        hc.1.width_pos hc.1.w_pos
        (Assay.SyncEncoding.reduce (encodePublicKey top.1 top.2) (encodeSignature top.1 top.2)
          (fun _ raw => readSignature top.1 top.2 raw)
          (Assay.SyncHierarchy.outerReduction (bodyScheme next rest) (bodyKey next rest)
            (levelReduce (lms := top.1) adv))) +
      ∑ guess, hssBound qs next rest hc.2
        (Assay.SyncHierarchy.innerReduction (byteScheme top.1 top.2) (signatureOf top.1 top.2)
          (bodyScheme next rest) (bodyKey next rest) guess (levelReduce (lms := top.1) adv))

/-- **Every level.** The strong unforgeability advantage against the HSS body with types `top`
on top of `rest` of an adversary with at most `qs` signing queries is at most `hssBound`. -/
theorem bodyScheme_strongUnforgeableAdvantage_le (qs : ℕ) : (top : LmsType × OtsType) →
    (rest : List (LmsType × OtsType)) → (hc : AllCompatible top rest) →
    (adv : UnforgeableAdversary unifSpec ByteArray (Epoch top rest) ByteArray ByteArray) →
    SigningQueryBound qs adv →
    (bodyScheme top rest).strongUnforgeableAdvantage ProbCompRuntime.probComp adv ≤
      hssBound qs top rest hc adv
  | top, [], hc, adv, hq => byteScheme_strongUnforgeableAdvantage_le hc qs adv hq
  | top, next :: rest, hc, adv, hq => by
    -- One level (`levelScheme_strongUnforgeableAdvantage_le`), then the levels below at each
    -- leaf, whose inner reductions make at most `qs` signing queries.
    refine (levelScheme_strongUnforgeableAdvantage_le hc.1 (bodyScheme next rest)
      (bodyKey next rest) (bodyScheme_keygen next rest) adv).trans
      (add_le_add le_rfl (Finset.sum_le_sum fun guess _ => ?_))
    exact bodyScheme_strongUnforgeableAdvantage_le qs next rest hc.2 _
      (Assay.SyncHierarchy.signingQueryBound_innerReduction _ _ _ _ guess _
        (Assay.SyncEncoding.signingQueryBound_reduce _ _ _ _ hq))

/-! ## The executable HSS functions -/

/-- `splitHss` reads one level at a time: when it splits `count + 1` pairs from `off`, the first
pair and the rest from its end are what `splitLevel` finds in the suffix from `off`. -/
theorem splitLevel_of_splitHss {raw : ByteArray} {count off : Nat}
    {pairs : List (ByteArray × ByteArray)} {last : ByteArray}
    (h : splitHss raw (count + 1) off = some (pairs, last)) :
    ∃ p ps off', pairs = p :: ps ∧
      splitLevel (raw.extract off raw.size) = some (p.1, p.2, raw.extract off' raw.size) ∧
      splitHss raw count off' = some (ps, last) := by
  -- The suffix from `off` has the same type codes at the same places, shifted by `off`.
  simp only [splitHss, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨sigLen, hsig, pkLen, hpk, h⟩ := h
  split_ifs at h with hgt
  · simp at h
  obtain ⟨⟨ps, last'⟩, hrest, h⟩ := Option.bind_eq_some_iff.1 h
  cases h
  have hle : off + sigLen + pkLen ≤ raw.size := by omega
  have hsfx : (raw.extract off raw.size).extract sigLen (raw.extract off raw.size).size =
      raw.extract (off + sigLen) raw.size := by
    rw [ByteArray.extract_extract, ByteArray.size_extract]; congr 1; omega
  refine ⟨_, ps, off + sigLen + pkLen, rfl, ?_, hrest⟩
  have hfit : sigLen + pkLen ≤ (raw.extract off raw.size).size := by
    rw [ByteArray.size_extract]; omega
  simp only [splitLevel, hsig, Option.bind_eq_bind, Option.bind_some]
  rw [hsfx, hpk, Option.bind_some, ite_eq_left hfit, ByteArray.extract_extract,
    ByteArray.extract_extract, ByteArray.extract_extract, ByteArray.size_extract]
  have e1 : min (off + sigLen) raw.size = off + sigLen := by omega
  have e2 : min (off + (sigLen + pkLen)) raw.size = off + sigLen + pkLen := by omega
  have e3 : min (off + (min raw.size raw.size - off)) raw.size = raw.size := by omega
  rw [e1, e2, e3, Nat.add_zero, ← Nat.add_assoc]

/-- The bytes of the body of an HSS signature at epoch `e`: the LMS signature of the top level at
its leaf, of the next level's public key and that key, then the body of the levels below; the
last level signs the message. -/
def bodySignature : (top : LmsType × OtsType) → (rest : List (LmsType × OtsType)) →
    Seed top rest → Epoch top rest → ByteArray → ByteArray
  | top, [], key, q, message => signatureOf top.1 top.2 key q message
  | top, next :: rest, seed, e, message =>
    signatureOf top.1 top.2 seed.1 e.1 (bodyKey next rest (seed.2 e.1)).1 ++
      (bodyKey next rest (seed.2 e.1)).1 ++ bodySignature next rest (seed.2 e.1) e.2 message

/-- The body signs deterministically, with `bodySignature`. -/
theorem bodyScheme_sign : (top : LmsType × OtsType) → (rest : List (LmsType × OtsType)) →
    (seed : Seed top rest) → (e : Epoch top rest) → (message : ByteArray) →
    (bodyScheme top rest).sign seed e message = pure (some (bodySignature top rest seed e message))
  | _, [], _, _, _ => rfl
  | top, next :: rest, seed, e, message => by
    -- The level below signs with `bodySignature`; `levelScheme` joins the three parts.
    change Option.map (joinLevel e) <$> (Option.map (fun s =>
        (signatureOf top.1 top.2 seed.1 e.1 (bodyKey next rest (seed.2 e.1)).1,
          (bodyKey next rest (seed.2 e.1)).1, s)) <$>
        (bodyScheme next rest).sign (seed.2 e.1) e.2 message) = _
    rw [bodyScheme_sign next rest (seed.2 e.1) e.2 message, map_pure, map_pure]
    rfl

/-- The HSS level (RFC 8554 § 6) of a key `(I, SEED)` signing at leaf `q`. -/
def levelOf (top : LmsType × OtsType) (key : Key top.1) (q : Fin (2 ^ top.1.h)) : HssLevel :=
  ⟨top.1, top.2, toBytes key.1, toBytes key.2, q.val⟩

/-- The HSS levels of a seed at an epoch, from the top: each level's key and leaf. -/
def hssLevels : (top : LmsType × OtsType) → (rest : List (LmsType × OtsType)) →
    Seed top rest → Epoch top rest → List HssLevel
  | top, [], key, q => [levelOf top key q]
  | top, next :: rest, seed, e => levelOf top seed.1 e.1 :: hssLevels next rest (seed.2 e.1) e.2

/-- The levels start with the top level. -/
theorem hssLevels_eq_cons (top : LmsType × OtsType) (rest : List (LmsType × OtsType))
    (seed : Seed top rest) (e : Epoch top rest) :
    ∃ tail, hssLevels top rest seed e =
      levelOf top (topKey top rest seed) (topEpoch top rest e) :: tail := by
  cases rest <;> exact ⟨_, rfl⟩

/-- There is one level per type. -/
theorem length_hssLevels : (top : LmsType × OtsType) → (rest : List (LmsType × OtsType)) →
    (seed : Seed top rest) → (e : Epoch top rest) →
    (hssLevels top rest seed e).length = rest.length + 1
  | _, [], _, _ => rfl
  | _, next :: rest, seed, e => by
    simp only [hssLevels, List.length_cons, length_hssLevels next rest (seed.2 e.1) e.2]

/-- The HSS public key of the levels is `u32str(L)` followed by the top level's LMS public key,
at every epoch. -/
theorem hssPublicKey_hssLevels (top : LmsType × OtsType) (rest : List (LmsType × OtsType))
    (seed : Seed top rest) (e : Epoch top rest) :
    hssPublicKey (hssLevels top rest seed e) =
      u32str (rest.length + 1) ++ (bodyKey top rest seed).1 := by
  obtain ⟨tail, htail⟩ := hssLevels_eq_cons top rest seed e
  have hlen := length_hssLevels top rest seed e
  rw [htail] at hlen ⊢
  simp only [hssPublicKey, hlen]
  rfl

/-- The parts of the executable HSS signature (`hssBody`) of the levels make up `bodySignature`. -/
theorem concatBytes_hssBody (message : ByteArray) : (top : LmsType × OtsType) →
    (rest : List (LmsType × OtsType)) → (seed : Seed top rest) → (e : Epoch top rest) →
    concatBytes (hssBody ((hssLevels top rest seed e).map
        fun lv => (lv, lv.lms.tree lv.ots lv.ident lv.seed)) message) =
      bodySignature top rest seed e message
  | _, [], _, _ => by
    simp only [hssLevels, List.map_cons, List.map_nil, hssBody, concatBytes_cons,
      concatBytes_nil, ByteArray.append_empty]
    rfl
  | top, next :: rest, seed, e => by
    -- The top level signs the next level's public key; the rest is the body below.
    have ih := concatBytes_hssBody message next rest (seed.2 e.1) e.2
    obtain ⟨tail, htail⟩ := hssLevels_eq_cons next rest (seed.2 e.1) e.2
    change concatBytes (hssBody ((levelOf top seed.1 e.1 :: hssLevels next rest (seed.2 e.1)
      e.2).map fun lv => (lv, lv.lms.tree lv.ots lv.ident lv.seed)) message) = _
    rw [htail] at ih ⊢
    simp only [List.map_cons] at ih ⊢
    rw [hssBody, concatBytes_cons, ih]
    rfl

/-- The leaf indices `q` that the LMS signatures of an HSS signature carry are the epoch's, one
signature per level. -/
def epochsMatch : (top : LmsType × OtsType) → (rest : List (LmsType × OtsType)) →
    Epoch top rest → List ByteArray → Bool
  | _, [], q, sigs => match sigs with
    | [sig] => readU32 sig 0 == some q.val
    | _ => false
  | _, next :: rest, e, sigs => match sigs with
    | sig :: sigs => readU32 sig 0 == some e.1.val && epochsMatch next rest e.2 sigs
    | [] => false

/-- `hssStep` stays at `none`. -/
theorem foldl_hssStep_none (pairs : List (ByteArray × ByteArray)) :
    pairs.foldl hssStep none = none := by
  induction pairs with
  | nil => rfl
  | cons p ps ih => exact ih

/-- **HSS verification checks the body.** If `splitHss` splits the suffix of `raw` from `off`
into `rest.length` pairs and a last signature, the chain of verifications from `key` reaches a
key under which the last signature verifies the message, and the leaf indices are those of the
epoch `e`, then the body scheme accepts the suffix at `e` under `key`. -/
theorem bodyScheme_verify_of_splitHss (raw message : ByteArray) :
    (top : LmsType × OtsType) → (rest : List (LmsType × OtsType)) → (key : ByteArray) →
    (e : Epoch top rest) → (off : Nat) → (pairs : List (ByteArray × ByteArray)) →
    (last key' : ByteArray) → splitHss raw rest.length off = some (pairs, last) →
    pairs.foldl hssStep (some key) = some key' → lmsVerify key' message last = true →
    epochsMatch top rest e (pairs.map Prod.fst ++ [last]) = true →
    (bodyScheme top rest).verify key e message (raw.extract off raw.size) = true
  | top, [], key, q, off, pairs, last, key', hsplit, hfold, hver, hep => by
    -- One level: the last signature is the whole suffix.
    simp only [List.length_nil, splitHss, Option.bind_eq_bind, Option.bind_eq_some_iff] at hsplit
    obtain ⟨len, -, hsplit⟩ := hsplit
    split_ifs at hsplit
    · simp at hsplit
    simp only [Option.some.injEq, Prod.mk.injEq] at hsplit
    obtain ⟨rfl, rfl⟩ := hsplit
    cases hfold
    simp only [List.map_nil, List.nil_append, epochsMatch] at hep
    simp only [bodyScheme, byteScheme, hver, hep, Bool.and_self]
  | top, next :: rest, key, e, off, pairs, last, key', hsplit, hfold, hver, hep => by
    -- The first pair is what `splitLevel` finds; its signature verifies the next key under
    -- `key`, and the levels below verify the rest from it.
    rw [List.length_cons] at hsplit
    obtain ⟨p, ps, off', rfl, hlevel, hrest⟩ := splitLevel_of_splitHss hsplit
    rw [List.foldl_cons] at hfold
    have hstep : lmsVerify key p.2 p.1 = true := by
      by_contra hne
      simp only [hssStep, Option.bind_some, hne, ↓reduceIte,
        foldl_hssStep_none, reduceCtorEq] at hfold
    simp only [hssStep, Option.bind_some, hstep, ↓reduceIte] at hfold
    simp only [List.map_cons, List.cons_append, epochsMatch, Bool.and_eq_true] at hep
    have ih := bodyScheme_verify_of_splitHss raw message next rest p.2 e.2 off' ps last key' hrest
      hfold hver hep.2
    change (match splitLevel (raw.extract off raw.size) with
      | some parts => (levelComposite top.1 top.2 (bodyScheme next rest)
          (bodyKey next rest)).verify key e message parts
      | none => false) = true
    rw [hlevel]
    simp only [Assay.SyncHierarchy.scheme, byteScheme, hstep, hep.1, ih, Bool.and_self]

/-- HSS (RFC 8554 § 6) with types `top` on top of `rest`, on the executable functions, as a
synchronized signature scheme whose epochs are the leaves of every level: key generation draws
a uniform seed and publishes `hssPublicKey` (`hssPublicKey_hssLevels`), signing at an epoch is
`hssSign` with each level at its leaf, and verification is `hssVerify` on a signature whose
LMS signatures carry the epoch's leaves. -/
noncomputable def hssScheme (top : LmsType × OtsType) (rest : List (LmsType × OtsType)) :
    SyncSignatureAlg ProbComp ByteArray ByteArray (Seed top rest) ByteArray (Epoch top rest) where
  keygen := (fun seed => (u32str (rest.length + 1) ++ (bodyKey top rest seed).1, seed)) <$>
    ($ᵗ Seed top rest)
  sign seed e message := pure (some (hssSign (hssLevels top rest seed e) message))
  verify pk e message raw := hssVerify pk message raw &&
    match splitHss raw rest.length 4 with
    | some (pairs, last) => epochsMatch top rest e (pairs.map Prod.fst ++ [last])
    | none => false

/-- A signature that HSS accepts, with at most eight levels, is `u32str(L - 1)` followed by a
body that the body scheme accepts under the top level's public key. -/
theorem hssScheme_verify (top : LmsType × OtsType) (rest : List (LmsType × OtsType))
    (hlevels : rest.length + 1 ≤ 8) (pk : ByteArray) (e : Epoch top rest)
    (message raw : ByteArray)
    (hv : (hssScheme top rest).verify (u32str (rest.length + 1) ++ pk) e message raw = true) :
    raw = u32str rest.length ++ raw.extract 4 raw.size ∧
      (bodyScheme top rest).verify pk e message (raw.extract 4 raw.size) = true := by
  -- `hssVerify` reads `L` back, so `Nspk = L - 1` and the body is split from offset 4.
  simp only [hssScheme, Bool.and_eq_true] at hv
  obtain ⟨hv, hep⟩ := hv
  unfold hssVerify at hv
  rw [readU32_u32str_append _ (by omega)] at hv
  split at hv
  · next levels nspk hL hN =>
    cases hL
    split_ifs at hv with hbad
    have hnspk : nspk = rest.length := by omega
    subst hnspk
    split at hv
    · exact absurd hv Bool.false_ne_true
    · next pairs last hsplit =>
      have hpk : (u32str (rest.length + 1) ++ pk).extract 4
          (u32str (rest.length + 1) ++ pk).size = pk :=
        Assay.Kat.Bytes.extract_append_size_size (u32str _) pk
      rw [hpk] at hv
      split at hv
      · next key hfold =>
        rw [hsplit] at hep
        have h4 : raw.extract 0 4 = u32str rest.length := extract_of_readU32 raw 0 _ hN
        have hsize : 4 ≤ raw.size := by
          unfold readU32 at hN
          split_ifs at hN with h
          omega
        refine ⟨?_, bodyScheme_verify_of_splitHss raw message top rest pk e 4 pairs last key
          hsplit hfold hv hep⟩
        rw [← h4, ByteArray.extract_append_extract, Nat.min_eq_left (Nat.zero_le _),
          Nat.max_eq_right hsize, ByteArray.extract_zero_size]
      · exact absurd hv Bool.false_ne_true
  · exact absurd hv Bool.false_ne_true

/-- HSS signing is `u32str(L - 1)` followed by the body's signature. -/
theorem hssScheme_sign (top : LmsType × OtsType) (rest : List (LmsType × OtsType))
    (seed : Seed top rest) (e : Epoch top rest) (message : ByteArray) :
    (hssScheme top rest).sign seed e message =
      Option.map (fun body => u32str rest.length ++ body) <$>
        (bodyScheme top rest).sign seed e message := by
  rw [bodyScheme_sign, map_pure]
  simp only [hssScheme, hssSign, length_hssLevels, Nat.add_sub_cancel, concatBytes_cons,
    concatBytes_hssBody, Option.map_some]

/-- **Strong unforgeability of HSS.** For one to eight levels whose LMS and LM-OTS types are
those of the tables with the same hash, the strong unforgeability advantage of an adversary
with at most `qs` signing queries against the executable HSS functions (`hssScheme`: `hssSign`,
`hssVerify`) is at most `hssBound`: the LMS bound of every level of every certified chain, for
the named reductions that `Assay.SyncEncoding` and `Assay.SyncHierarchy` build. -/
theorem hssScheme_strongUnforgeableAdvantage_le (top : LmsType × OtsType)
    (rest : List (LmsType × OtsType)) (hlevels : rest.length + 1 ≤ 8)
    (hc : AllCompatible top rest) (qs : ℕ)
    (adv : UnforgeableAdversary unifSpec ByteArray (Epoch top rest) ByteArray ByteArray)
    (hq : SigningQueryBound qs adv) :
    (hssScheme top rest).strongUnforgeableAdvantage ProbCompRuntime.probComp adv ≤
      hssBound qs top rest hc
        (Assay.SyncEncoding.reduce (fun pk => u32str (rest.length + 1) ++ pk)
          (fun _ body => u32str rest.length ++ body) (fun _ raw => raw.extract 4 raw.size)
          adv) := by
  -- The executable functions encode the body (`hssScheme_sign`, `hssScheme_verify`), whose
  -- bound is `bodyScheme_strongUnforgeableAdvantage_le`.
  refine (Assay.SyncEncoding.strongUnforgeableAdvantage_le_reduce (bodyScheme top rest)
    (hssScheme top rest) (fun pk => u32str (rest.length + 1) ++ pk)
    (fun _ body => u32str rest.length ++ body) (fun _ raw => raw.extract 4 raw.size) ?_
    (hssScheme_sign top rest) (hssScheme_verify top rest hlevels) _ adv).trans ?_
  · rw [bodyScheme_keygen, Functor.map_map]
    rfl
  · exact bodyScheme_strongUnforgeableAdvantage_le qs top rest hc _
      (Assay.SyncEncoding.signingQueryBound_reduce _ _ _ _ hq)

/-! ## Honest signatures pass the security verifiers -/

/-- An LMS signature at leaf `q` starts with `u32str(q)`. -/
theorem readU32_signatureOf {lms : LmsType} {ots : OtsType} (hc : Compatible lms ots)
    (key : Key lms) (q : Fin (2 ^ lms.h)) (message : ByteArray) :
    readU32 (signatureOf lms ots key q message) 0 = some q.val :=
  HssLevel.readU32_signLeaf (lv := levelOf (lms, ots) key q)
    ⟨hc.lms_mem, hc.ots_mem, size_toBytes _, q.isLt⟩ _ message

/-- **Honest LMS signatures pass `byteScheme`'s verifier**, leaf check included: the signature
at leaf `q` verifies at epoch `q` under the key's public key. -/
theorem byteScheme_verify_sign {lms : LmsType} {ots : OtsType} (hc : Compatible lms ots)
    (key : Key lms) (q : Fin (2 ^ lms.h)) (message : ByteArray) :
    (byteScheme lms ots).verify (publicKeyOf lms ots key) q message
      (signatureOf lms ots key q message) = true := by
  simp only [byteScheme, readU32_signatureOf hc, beq_self_eq_true, Bool.and_true]
  exact HssLevel.lmsVerify_signLeaf (lv := levelOf (lms, ots) key q)
    ⟨hc.lms_mem, hc.ots_mem, size_toBytes _, q.isLt⟩ message

/-- Every level of compatible types at a seed and an epoch is well formed. -/
theorem wellFormed_hssLevels : (top : LmsType × OtsType) → (rest : List (LmsType × OtsType)) →
    AllCompatible top rest → (seed : Seed top rest) → (e : Epoch top rest) →
    ∀ lv ∈ hssLevels top rest seed e, lv.WellFormed
  | top, [], hc, key, q, lv, hlv => by
    simp only [hssLevels, List.mem_singleton] at hlv
    subst hlv
    exact ⟨hc.lms_mem, hc.ots_mem, size_toBytes _, q.isLt⟩
  | top, next :: rest, hc, seed, e, lv, hlv => by
    simp only [hssLevels, List.mem_cons] at hlv
    rcases hlv with rfl | hlv
    · exact ⟨hc.1.lms_mem, hc.1.ots_mem, size_toBytes _, e.1.isLt⟩
    · exact wellFormed_hssLevels next rest hc.2 (seed.2 e.1) e.2 lv hlv

/-- Signatures whose leaf indices are those of the levels at an epoch match the epoch. -/
theorem epochsMatch_of_leaves : (top : LmsType × OtsType) →
    (rest : List (LmsType × OtsType)) → (seed : Seed top rest) → (e : Epoch top rest) → (sigs : List ByteArray) →
    sigs.map (readU32 · 0) = (hssLevels top rest seed e).map (some ·.q) →
    epochsMatch top rest e sigs = true
  | top, [], key, q, sigs, h => by
    match sigs, h with
    | [sig], h =>
      simp only [hssLevels, List.map_cons, List.map_nil, List.cons.injEq] at h
      simp [epochsMatch, h.1, levelOf]
    | [], h => simp [hssLevels] at h
    | _ :: _ :: _, h => simp [hssLevels] at h
  | top, next :: rest, seed, e, sigs, h => by
    match sigs, h with
    | sig :: sigs, h =>
      simp only [hssLevels, List.map_cons, List.cons.injEq] at h
      simp only [epochsMatch, h.1, levelOf, beq_self_eq_true, Bool.true_and]
      exact epochsMatch_of_leaves next rest (seed.2 e.1) e.2 sigs h.2
    | [], h => simp [hssLevels] at h

/-- **Honest HSS signatures pass `hssScheme`'s verifier**, epoch check included: for one to
eight levels of compatible types, the signature at an epoch verifies at that epoch under the
seed's public key. -/
theorem hssScheme_verify_sign (top : LmsType × OtsType) (rest : List (LmsType × OtsType))
    (hlevels : rest.length + 1 ≤ 8) (hc : AllCompatible top rest) (seed : Seed top rest)
    (e : Epoch top rest) (message : ByteArray) :
    (hssScheme top rest).verify (u32str (rest.length + 1) ++ (bodyKey top rest seed).1) e message
      (hssSign (hssLevels top rest seed e) message) = true := by
  -- `hssVerify_sign` gives the first conjunct; `splitHss_hssBody` splits the signature into
  -- LMS signatures carrying the levels' leaves, which `epochsMatch_of_leaves` reads.
  have hwf := wellFormed_hssLevels top rest hc seed e
  have hlen := length_hssLevels top rest seed e
  simp only [hssScheme, Bool.and_eq_true]
  refine ⟨?_, ?_⟩
  · rw [← hssPublicKey_hssLevels top rest seed e]
    exact hssVerify_sign _ (by intro h; simp [h] at hlen) (by omega) hwf message
  · obtain ⟨tail, htail⟩ := hssLevels_eq_cons top rest seed e
    rw [htail] at hwf hlen ⊢
    have hlen' : tail.length = rest.length := by simp at hlen; omega
    obtain ⟨pairs, last, key, hsplit, -, -, hleaves⟩ :=
      splitHss_hssBody message tail _ (u32str tail.length) hwf
    have hsign : hssSign (levelOf top (topKey top rest seed) (topEpoch top rest e) :: tail)
        message = u32str tail.length ++ concatBytes (hssBody
          ((levelOf top (topKey top rest seed) (topEpoch top rest e) :: tail).map
            fun l => (l, l.tree)) message) := by
      simp only [hssSign, List.length_cons, Nat.add_sub_cancel, concatBytes_cons]
    rw [hsign, ← hlen', ← size_u32str tail.length, hsplit]
    have h := epochsMatch_of_leaves top rest seed e (pairs.map Prod.fst ++ [last])
    rw [htail] at h
    exact h hleaves

end LMS.Gxmss
