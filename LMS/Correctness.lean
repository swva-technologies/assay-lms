/-
Copyright (c) 2026 swva-technologies. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import LMS.Hss
public import LMS.Bytes
public import LMS.TreeSpec

/-!
# Correctness

Honest signatures verify, on the byte-level definitions the test vectors run.

* `OtsType.candidate_sign`: the public-key candidate (Algorithm 4b) of an LM-OTS signature
  (Algorithm 3) is the signer's public key hash (Algorithm 1). Signing runs chain `i` for its
  digit `a_i`, verification for the remaining `2^w - 1 - a_i` steps from position `a_i`, and
  VCVio's `IndexedChain.chain_add` composes the two.
* `LmsType.lmsVerify_sign`: an LMS signature at any leaf `q < 2^h` verifies (Algorithm 6)
  under the public key of the tree. The signature is read back field by field, the
  authentication path is the specification's siblings (`path_tree`), and climbing from the
  leaf reaches the root (`climb_node`).
* `hssVerify_sign`: an HSS signature over one to eight well-formed levels verifies
  (Algorithm 10) under the HSS public key. `splitHss_hssBody` shows by induction on the levels
  that parsing recovers each (signature, public key) pair and that each level's signature
  verifies the next level's key.

The hypotheses are what the definitions leave to the caller: known types (`lmsTypes`,
`otsTypes`), a 16-byte identifier, a leaf inside the tree, an `n`-byte randomizer and, for
HSS, at most eight levels.
-/

@[expose] public section

namespace LMS

open VCVio.Algorithms.IndexedChain Assay.Kat.Bytes

namespace OtsType

variable (t : OtsType)

/-- A digit is below `2^w`. -/
theorem coef_lt (s : ByteArray) (i : Nat) : t.coef s i < 2 ^ t.w :=
  Nat.mod_lt _ (Nat.two_pow_pos _)

/-- There are `p` digits: those of the message hash, then of its checksum. -/
theorem length_digits (s : ByteArray) : (t.digits s).length = t.p := by
  simp [digits]

/-- Every digit is below `2^w`. -/
theorem digits_lt (s : ByteArray) (i : Nat) (hi : i < (t.digits s).length) :
    (t.digits s)[i] < 2 ^ t.w := by
  simp only [digits, List.getElem_map]
  exact t.coef_lt _ _

/-- Every chain value has `n` bytes, given a start of `n` bytes. -/
theorem size_chain (ident : ByteArray) (q i start steps : Nat) (v : ByteArray)
    (hv : v.size = t.n) : (chain (t.chainStep ident q i) start steps v).size = t.n := by
  induction steps with
  | zero => simpa using hv
  | succ steps _ => simp [chain_succ, chainStep, n]

/-- Running a chain to position `a`, then from `a` to the end, is the whole chain. -/
theorem chain_rest (ident : ByteArray) (q i a : Nat) (ha : a < 2 ^ t.w) (v : ByteArray) :
    chain (t.chainStep ident q i) a (2 ^ t.w - 1 - a) (chain (t.chainStep ident q i) 0 a v) =
      chain (t.chainStep ident q i) 0 (2 ^ t.w - 1) v := by
  have h := chain_add (t.chainStep ident q i) 0 a (2 ^ t.w - 1 - a) v
  rw [Nat.zero_add, show a + (2 ^ t.w - 1 - a) = 2 ^ t.w - 1 by omega] at h
  exact h.symm

/-- **LM-OTS correctness.** For a private key of `p` elements of `n` bytes, a randomizer of `n`
bytes and every message, the candidate public key of the signature is the public key hash. -/
theorem candidate_sign (hcode : t.code < 2 ^ 32) (ident : ByteArray) (q : Nat)
    (x : List ByteArray) (hx : x.length = t.p) (hxn : ∀ xi ∈ x, xi.size = t.n)
    (c : ByteArray) (hc : c.size = t.n) (message : ByteArray) :
    t.candidate ident q (t.sign ident q x c message) message = some (t.publicK ident q x) := by
  -- The signature is `u32str(type) || C || y`, every block of `y` of `n` bytes.
  set a := t.digits (t.messageHash ident q c message) with ha
  have hlenA : a.length = t.p := t.length_digits _
  set ys := (x.zip a).zipIdx.map fun ((xi, ai), i) => chain (t.chainStep ident q i) 0 ai xi
    with hys
  have hlenYs : ys.length = t.p := by simp [hys, hx, hlenA]
  have hysGet : ∀ i (hi : i < ys.length), ys[i] =
      chain (t.chainStep ident q i) 0 (a[i]'(by omega)) (x[i]'(by omega)) := by
    intro i hi
    simp [hys]
  have hysn : ∀ y ∈ ys, y.size = t.n := by
    intro y hy
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
    rw [hysGet i hi]
    exact t.size_chain _ _ _ _ _ _ (hxn _ (List.getElem_mem _))
  have hcys : ∀ y ∈ c :: ys, y.size = t.n := by
    intro y hy
    rcases List.mem_cons.1 hy with rfl | hy
    · exact hc
    · exact hysn y hy
  have hsig : t.sign ident q x c message = u32str t.code ++ concatBytes (c :: ys) := by
    simp [sign, hys, ha]
  have hsize : (t.sign ident q x c message).size = t.signatureBytes := by
    rw [hsig, ByteArray.size_append, size_u32str, size_concatBytes_of_uniform t.n _ hcys]
    simp [signatureBytes, hlenYs]
  -- Reading back: the type, `C`, and each `y[i]`.
  have hblock : ∀ i (hi : i < t.p + 1),
      (t.sign ident q x c message).extract (4 + t.n * i) (4 + t.n * (i + 1)) =
        (c :: ys)[i]'(by simp; omega) := by
    intro i hi
    rw [hsig, ByteArray.extract_append_size_add' (size_u32str _).symm]
    exact extract_concatBytes_of_uniform t.n _ hcys i (by simp; omega)
  have hc' : (t.sign ident q x c message).extract 4 (4 + t.n) = c := by
    simpa using hblock 0 (by omega)
  have hys' : (List.range t.p).map (fun i => (t.sign ident q x c message).extract
      (4 + t.n * (i + 1)) (4 + t.n * (i + 2))) = ys := by
    apply List.ext_getElem (by simp [hlenYs])
    intro i h1 h2
    simp only [List.getElem_map, List.getElem_range]
    simpa using hblock (i + 1) (by simp at h1; omega)
  have hcode : readU32 (t.sign ident q x c message) 0 = some t.code := by
    rw [hsig]
    exact readU32_u32str_append _ hcode _
  simp only [candidate, hsize, hcode, ne_eq, not_true_eq_false, ite_false, hc', hys', ← ha,
    publicK, Option.some.injEq]
  congr 3
  apply List.ext_getElem (by simp [hlenYs, hlenA, hx])
  intro i h1 h2
  have hiYs : i < ys.length := by simp at h1; omega
  simp only [List.getElem_map, List.getElem_zipIdx, List.getElem_zip, Nat.zero_add]
  rw [hysGet i hiYs]
  exact t.chain_rest ident q i _ (t.digits_lt _ i (by rw [← ha]; omega)) _

/-- An LM-OTS signature starts with its type code. -/
theorem readU32_sign_append (hcode : t.code < 2 ^ 32) (ident : ByteArray) (q : Nat)
    (x : List ByteArray) (c message b : ByteArray) :
    readU32 (t.sign ident q x c message ++ b) 0 = some t.code := by
  simp only [sign, concatBytes_append, concatBytes_cons, ByteArray.append_assoc]
  exact readU32_u32str_append _ hcode _

/-- An LM-OTS signature of a well-formed private key has `4 + n * (p + 1)` bytes. -/
theorem size_sign (ident : ByteArray) (q : Nat) (x : List ByteArray) (hx : x.length = t.p)
    (hxn : ∀ xi ∈ x, xi.size = t.n) (c : ByteArray) (hc : c.size = t.n) (message : ByteArray) :
    (t.sign ident q x c message).size = t.signatureBytes := by
  have hcys : ∀ y ∈ c :: (x.zip (t.digits (t.messageHash ident q c message))).zipIdx.map
      (fun ((xi, ai), i) => chain (t.chainStep ident q i) 0 ai xi), y.size = t.n := by
    intro y hy
    rcases List.mem_cons.1 hy with rfl | hy
    · exact hc
    · obtain ⟨⟨⟨xi, ai⟩, i⟩, hmem, rfl⟩ := List.mem_map.1 hy
      exact t.size_chain _ _ _ _ _ _ (hxn _ (List.of_mem_zip (List.fst_mem_of_mem_zipIdx hmem)).1)
  have hsig : t.sign ident q x c message = u32str t.code ++ concatBytes (c ::
      (x.zip (t.digits (t.messageHash ident q c message))).zipIdx.map
        (fun ((xi, ai), i) => chain (t.chainStep ident q i) 0 ai xi)) := by
    simp [sign]
  rw [hsig, ByteArray.size_append, size_u32str, size_concatBytes_of_uniform t.n _ hcys]
  simp [signatureBytes, hx, t.length_digits]

/-- Every element of a private key from a seed has `n` bytes. -/
theorem size_privateKey (ident seed : ByteArray) (q : Nat) :
    ∀ xi ∈ t.privateKey ident seed q, xi.size = t.n := by
  intro xi hxi
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hxi
  simp [privateElement, n]

/-- A private key from a seed has `p` elements. -/
theorem length_privateKey (ident seed : ByteArray) (q : Nat) :
    (t.privateKey ident seed q).length = t.p := by
  simp [privateKey]

end OtsType

/-- Each LM-OTS type is found by its code. -/
theorem OtsType.ofCode?_code {t : OtsType} (ht : t ∈ otsTypes) : OtsType.ofCode? t.code = some t := by
  simp only [otsTypes, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- Every LM-OTS type code fits in four bytes. -/
theorem OtsType.code_lt {t : OtsType} (ht : t ∈ otsTypes) : t.code < 2 ^ 32 := by
  have : ∀ t ∈ otsTypes, t.code < 2 ^ 32 := by decide
  exact this t ht

namespace LmsType

variable (t : LmsType)

/-- Each LMS type is found by its code. -/
theorem ofCode?_code {t : LmsType} (ht : t ∈ lmsTypes) : LmsType.ofCode? t.code = some t := by
  simp only [lmsTypes, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- Every LMS type code fits in four bytes. -/
theorem code_lt {t : LmsType} (ht : t ∈ lmsTypes) : t.code < 2 ^ 32 := by
  have : ∀ t ∈ lmsTypes, t.code < 2 ^ 32 := by decide
  exact this t ht

/-- Every LMS tree has height at most 25. -/
theorem h_le {t : LmsType} (ht : t ∈ lmsTypes) : t.h ≤ 25 := by
  have : ∀ t ∈ lmsTypes, t.h ≤ 25 := by decide
  exact this t ht

/-- Every node of the tree has `m` bytes, given leaves of `m` bytes. -/
theorem size_node (ident : ByteArray) (leaf : Nat → ByteArray) (hleaf : ∀ j, (leaf j).size = t.m) :
    ∀ lv j, (t.node ident leaf lv j).size = t.m
  | 0, j => by simpa [node] using hleaf j
  | lv + 1, j => by simp [node, interiorHash, m]

/-- A leaf hash has `m` bytes. -/
theorem size_leafOf (ots : OtsType) (ident seed : ByteArray) (q : Nat) :
    (t.leafOf ots ident seed q).size = t.m := by
  simp [leafOf, leafHash, m]

/-- The root of the executable tree is the specification's root. -/
theorem root_tree (ots : OtsType) (ident seed : ByteArray) :
    t.root (t.tree ots ident seed) = t.node ident (t.leafOf ots ident seed) t.h 0 :=
  t.tree_getElem ots ident seed t.h 0 le_rfl (by simp)

/-- The authentication path of the executable tree is the specification's siblings. -/
theorem path_tree (ots : OtsType) (ident seed : ByteArray) (q : Nat) (hq : q < 2 ^ t.h) :
    t.path (t.tree ots ident seed) q = (List.range t.h).map fun i =>
      t.node ident (t.leafOf ots ident seed) (0 + i) ((q / 2 ^ i) ^^^ 1) := by
  simp only [path, Nat.zero_add]
  apply List.map_congr_left
  intro lv hlv
  have hlv : lv < t.h := List.mem_range.1 hlv
  apply t.tree_getElem ots ident seed lv _ hlv.le
  have hdiv : q / 2 ^ lv < 2 ^ (t.h - lv) := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add,
      show t.h - lv + lv = t.h by omega]
    exact hq
  have hone : 1 < 2 ^ (t.h - lv) := Nat.one_lt_two_pow (by omega)
  exact Nat.xor_lt_two_pow hdiv hone

/-- The public key starts with its LMS type code and has `24 + m` bytes. -/
theorem publicKey_layout {t : LmsType} (ht : t ∈ lmsTypes) (ots : OtsType) (ident root : ByteArray)
    (hident : ident.size = 16) (hroot : root.size = t.m) :
    readU32 (t.publicKey ots ident root) 0 = some t.code ∧
      (t.publicKey ots ident root).size = t.publicKeyBytes := by
  have hpk : t.publicKey ots ident root = u32str t.code ++ (u32str ots.code ++ (ident ++ root)) := by
    simp [publicKey, ByteArray.append_empty]
  refine ⟨?_, ?_⟩
  · rw [hpk]; exact readU32_u32str_append _ (code_lt ht) _
  · simp [hpk, ByteArray.size_append, hident, hroot, publicKeyBytes]; omega

/-- The public key parses back into its types, identifier and root. -/
theorem parse?_publicKey {t : LmsType} (ht : t ∈ lmsTypes) {ots : OtsType} (hots : ots ∈ otsTypes)
    (ident root : ByteArray) (hident : ident.size = 16) (hroot : root.size = t.m) :
    LmsPublicKey.parse? (t.publicKey ots ident root) = some ⟨t, ots, ident, root⟩ := by
  have hpk : t.publicKey ots ident root = u32str t.code ++ (u32str ots.code ++ (ident ++ root)) := by
    simp [publicKey, ByteArray.append_empty]
  have h0 : readU32 (t.publicKey ots ident root) 0 = some t.code := by
    rw [hpk]; exact readU32_u32str_append _ (code_lt ht) _
  have h4 : readU32 (t.publicKey ots ident root) 4 = some ots.code := by
    rw [hpk, show (4 : Nat) = (u32str t.code).size from rfl, readU32_append_size]
    exact readU32_u32str_append _ (OtsType.code_lt hots) _
  have hsize : (t.publicKey ots ident root).size = t.publicKeyBytes := by
    simp [hpk, ByteArray.size_append, hident, hroot, publicKeyBytes]; omega
  have hid : (t.publicKey ots ident root).extract 8 24 = ident := by
    rw [hpk, ← ByteArray.append_assoc, show (8 : Nat) = (u32str t.code ++ u32str ots.code).size + 0
      by simp [ByteArray.size_append], show (24 : Nat) = (u32str t.code ++ u32str ots.code).size + 16
      by simp [ByteArray.size_append], ByteArray.extract_append_size_add, ← hident]
    exact ByteArray.extract_append_eq_left rfl
  have hrt : (t.publicKey ots ident root).extract 24 t.publicKeyBytes = root := by
    rw [hpk, ← ByteArray.append_assoc, ← ByteArray.append_assoc]
    apply ByteArray.extract_append_eq_right <;> simp [ByteArray.size_append, hident, hroot,
      publicKeyBytes]
  simp [LmsPublicKey.parse?, h0, h4, ofCode?_code ht, OtsType.ofCode?_code hots, hsize, hid, hrt]

/-- The layout of an honest LMS signature that HSS parsing reads: the LM-OTS type code at
byte 4, the LMS type code after the LM-OTS signature, and `signatureBytes` bytes in all. -/
theorem sign_layout {t : LmsType} (ht : t ∈ lmsTypes) {ots : OtsType} (hots : ots ∈ otsTypes)
    (ident seed : ByteArray) (q : Nat) (hq : q < 2 ^ t.h) (c : ByteArray) (hc : c.size = ots.n)
    (message : ByteArray) :
    readU32 (t.sign ots ident seed (t.tree ots ident seed) q c message) 4 = some ots.code ∧
      readU32 (t.sign ots ident seed (t.tree ots ident seed) q c message)
        (4 + ots.signatureBytes) = some t.code ∧
      (t.sign ots ident seed (t.tree ots ident seed) q c message).size = t.signatureBytes ots := by
  -- The signature is `u32str(q) || lmots_signature || u32str(type) || path`.
  set levels := t.tree ots ident seed with hlevels
  set osig := ots.sign ident q (ots.privateKey ident seed q) c message with hosig
  have hosz : osig.size = ots.signatureBytes :=
    ots.size_sign ident q _ (ots.length_privateKey _ _ _) (ots.size_privateKey _ _ _) c hc message
  have hpathsz : ∀ y ∈ t.path levels q, y.size = t.m := by
    intro y hy
    rw [t.path_tree ots ident seed q hq] at hy
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hy
    exact t.size_node ident _ (t.size_leafOf ots ident seed) _ _
  have hPsz : (concatBytes (t.path levels q)).size = t.m * t.h := by
    rw [size_concatBytes_of_uniform t.m _ hpathsz]
    simp [path]
  have hsig : t.sign ots ident seed levels q c message =
      u32str q ++ (osig ++ (u32str t.code ++ concatBytes (t.path levels q))) := by
    simp [sign, hosig]
  refine ⟨?_, ?_, ?_⟩
  · rw [hsig, show (4 : Nat) = (u32str q).size from rfl, readU32_append_size]
    exact ots.readU32_sign_append (OtsType.code_lt hots) _ _ _ _ _ _
  · rw [hsig, show 4 + ots.signatureBytes = (u32str q).size + (osig.size + 0) by simp [hosz],
      readU32_append_size_add, readU32_append_size_add]
    exact readU32_u32str_append _ (code_lt ht) _
  · simp [hsig, ByteArray.size_append, hosz, hPsz, signatureBytes]
    rw [Nat.mul_comm]; omega

/-- **LMS correctness, root candidate.** For known types, a 16-byte identifier, a leaf
`q < 2^h` and an `n`-byte randomizer, the root candidate (Algorithm 6a) of the signature at
leaf `q` is the root of the tree. -/
theorem candidate_sign {t : LmsType} (ht : t ∈ lmsTypes) {ots : OtsType} (hots : ots ∈ otsTypes)
    (ident seed : ByteArray) (q : Nat) (hq : q < 2 ^ t.h) (c : ByteArray) (hc : c.size = ots.n)
    (message : ByteArray) :
    (⟨t, ots, ident, t.root (t.tree ots ident seed)⟩ : LmsPublicKey).candidate message
      (t.sign ots ident seed (t.tree ots ident seed) q c message) =
      some (t.root (t.tree ots ident seed)) := by
  -- The signature is `u32str(q) || lmots_signature || u32str(type) || path`; read each part
  -- back, then climb with `climb_node`.
  obtain ⟨h4, hE, hsize⟩ := sign_layout ht hots ident seed q hq c hc message
  set levels := t.tree ots ident seed with hlevels
  set x := ots.privateKey ident seed q with hx
  set osig := ots.sign ident q x c message with hosig
  set sig := t.sign ots ident seed levels q c message with hsigdef
  have hosz : osig.size = ots.signatureBytes :=
    ots.size_sign ident q x (ots.length_privateKey _ _ _) (ots.size_privateKey _ _ _) c hc message
  have hpathEq := t.path_tree ots ident seed q hq
  have hpathsz : ∀ y ∈ t.path levels q, y.size = t.m := by
    intro y hy
    rw [hpathEq] at hy
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hy
    exact t.size_node ident _ (t.size_leafOf ots ident seed) _ _
  have hpathlen : (t.path levels q).length = t.h := by simp [path]
  set P := concatBytes (t.path levels q) with hP
  have hPsz : P.size = t.m * t.h := by
    rw [hP, size_concatBytes_of_uniform t.m _ hpathsz, hpathlen]
  have hsig : sig = u32str q ++ (osig ++ (u32str t.code ++ P)) := by
    simp [hsigdef, sign, hosig, hx, hP]
  have hq32 : q < 2 ^ 32 :=
    lt_of_lt_of_le hq (Nat.pow_le_pow_right (by decide) (by have := h_le ht; omega))
  have h0 : readU32 sig 0 = some q := by
    rw [hsig]; exact readU32_u32str_append _ hq32 _
  have hext : sig.extract 4 (4 + ots.signatureBytes) = osig := by
    have h := ByteArray.extract_append_size_add' (a := u32str q)
      (b := osig ++ (u32str t.code ++ P)) (i := 0) (j := osig.size) (k := 4) rfl
    rw [Nat.add_zero, hosz] at h
    rw [hsig, h]
    exact ByteArray.extract_append_eq_left hosz.symm
  have hpath : (List.range t.h).map (fun i => sig.extract (4 + ots.signatureBytes + 4 + t.m * i)
      (4 + ots.signatureBytes + 4 + t.m * (i + 1))) = t.path levels q := by
    have hA : sig = (u32str q ++ osig ++ u32str t.code) ++ P := by
      rw [hsig]; simp [ByteArray.append_assoc]
    have hAsz : (u32str q ++ osig ++ u32str t.code).size = 4 + ots.signatureBytes + 4 := by
      simp [ByteArray.size_append, hosz]
    apply List.ext_getElem (by simp [hpathlen])
    intro i h1 h2
    simp only [List.getElem_map, List.getElem_range]
    rw [hA, ByteArray.extract_append_size_add' hAsz.symm]
    exact extract_concatBytes_of_uniform t.m _ hpathsz i h2
  have hkc : ots.candidate ident q osig message = some (ots.publicK ident q x) :=
    ots.candidate_sign (OtsType.code_lt hots) ident q x (ots.length_privateKey _ _ _)
      (ots.size_privateKey _ _ _) c hc message
  have hleaf : t.leafHash ident (2 ^ t.h + q) (ots.publicK ident q x) =
      t.node ident (t.leafOf ots ident seed) 0 q := rfl
  have hclimb := t.climb_node ident (t.leafOf ots ident seed) t.h 0 q (by simp) hq
  unfold LmsPublicKey.candidate
  simp only [h0, h4, hE, hsize, hext, hpath, Option.bind_eq_bind, Option.bind_some, ne_eq,
    not_true_eq_false, ↓reduceIte, ge_iff_le, Nat.not_le.2 hq, hkc]
  rw [hleaf, hlevels, hpathEq, root_tree, hclimb]

/-- The root of the tree has `m` bytes. -/
theorem size_root_tree (ots : OtsType) (ident seed : ByteArray) :
    (t.root (t.tree ots ident seed)).size = t.m := by
  rw [root_tree]
  exact t.size_node ident _ (t.size_leafOf ots ident seed) _ _

/-- **LMS correctness.** For every LMS and LM-OTS type, a 16-byte identifier, every seed, every
leaf `q < 2^h`, an `n`-byte randomizer and every message, the signature at leaf `q` verifies
(Algorithm 6) under the public key of the tree. -/
theorem lmsVerify_sign {t : LmsType} (ht : t ∈ lmsTypes) {ots : OtsType} (hots : ots ∈ otsTypes)
    (ident : ByteArray) (hident : ident.size = 16) (seed : ByteArray) (q : Nat)
    (hq : q < 2 ^ t.h) (c : ByteArray) (hc : c.size = ots.n) (message : ByteArray) :
    lmsVerify (t.publicKey ots ident (t.root (t.tree ots ident seed))) message
      (t.sign ots ident seed (t.tree ots ident seed) q c message) = true := by
  rw [lmsVerify, parse?_publicKey ht hots ident _ hident (t.size_root_tree ots ident seed)]
  simp only [candidate_sign ht hots ident seed q hq c hc message, beq_self_eq_true]

end LmsType

/-- The length of an LMS signature at the start of a byte string is read from its type codes. -/
theorem lmsSignatureLength?_append {lms : LmsType} (hl : lms ∈ lmsTypes) {ots : OtsType}
    (ho : ots ∈ otsTypes) (s rest : ByteArray) (h4 : readU32 s 4 = some ots.code)
    (hE : readU32 s (4 + ots.signatureBytes) = some lms.code)
    (hs : s.size = lms.signatureBytes ots) : lmsSignatureLength? (s ++ rest) = some s.size := by
  have hle : 4 + ots.signatureBytes + 4 ≤ s.size := by rw [hs, LmsType.signatureBytes]; omega
  simp only [lmsSignatureLength?, readU32_append_left s rest 4 (by omega), h4,
    readU32_append_left s rest _ hle, hE, OtsType.ofCode?_code ho, LmsType.ofCode?_code hl, hs,
    Option.bind_eq_bind, Option.bind_some]

/-- The length of an LMS public key at the start of a byte string is read from its type code. -/
theorem lmsPublicKeyLength?_append {lms : LmsType} (hl : lms ∈ lmsTypes) (p rest : ByteArray)
    (h0 : readU32 p 0 = some lms.code) (hp : p.size = lms.publicKeyBytes) :
    lmsPublicKeyLength? (p ++ rest) = some p.size := by
  have hle : 0 + 4 ≤ p.size := by rw [hp, LmsType.publicKeyBytes]; omega
  simp only [lmsPublicKeyLength?, readU32_append_left p rest 0 hle, h0, LmsType.ofCode?_code hl,
    hp, Option.bind_eq_bind, Option.bind_some]

namespace HssLevel

/-- A level that HSS signing handles: known types, a 16-byte identifier and a leaf of its
tree. -/
def WellFormed (lv : HssLevel) : Prop :=
  lv.lms ∈ lmsTypes ∧ lv.ots ∈ otsTypes ∧ lv.ident.size = 16 ∧ lv.q < 2 ^ lv.lms.h

/-- The tree of a level. -/
abbrev tree (lv : HssLevel) : List (Array ByteArray) := lv.lms.tree lv.ots lv.ident lv.seed

/-- A level's randomizer has `n` bytes. -/
theorem size_randomizer (lv : HssLevel) :
    (lv.ots.randomizer lv.ident lv.seed lv.q).size = lv.ots.n := by
  simp [OtsType.randomizer, OtsType.n]

/-- A level's signature verifies under its public key. -/
theorem lmsVerify_signLeaf {lv : HssLevel} (h : lv.WellFormed) (message : ByteArray) :
    lmsVerify (lv.publicKey lv.tree) message (lv.signLeaf lv.tree message) = true :=
  LmsType.lmsVerify_sign h.1 h.2.1 lv.ident h.2.2.1 lv.seed lv.q h.2.2.2 _ lv.size_randomizer
    message

/-- A level's signature, followed by anything, starts with an LMS signature of its length. -/
theorem lmsSignatureLength?_signLeaf {lv : HssLevel} (h : lv.WellFormed) (message rest : ByteArray) :
    lmsSignatureLength? (lv.signLeaf lv.tree message ++ rest) =
      some (lv.signLeaf lv.tree message).size := by
  obtain ⟨h4, hE, hs⟩ := LmsType.sign_layout h.1 h.2.1 lv.ident lv.seed lv.q h.2.2.2 _
    lv.size_randomizer message
  exact lmsSignatureLength?_append h.1 h.2.1 _ rest h4 hE hs

/-- A level's public key, followed by anything, starts with an LMS public key of its length. -/
theorem lmsPublicKeyLength?_publicKey {lv : HssLevel} (h : lv.WellFormed) (rest : ByteArray) :
    lmsPublicKeyLength? (lv.publicKey lv.tree ++ rest) = some (lv.publicKey lv.tree).size := by
  obtain ⟨h0, hp⟩ := LmsType.publicKey_layout h.1 lv.ots lv.ident _ h.2.2.1
    (lv.lms.size_root_tree lv.ots lv.ident lv.seed)
  exact lmsPublicKeyLength?_append h.1 _ rest h0 hp

/-- A level's signature starts with its leaf index `u32str(q)`. -/
theorem readU32_signLeaf {lv : HssLevel} (h : lv.WellFormed) (levels : List (Array ByteArray))
    (message : ByteArray) : readU32 (lv.signLeaf levels message) 0 = some lv.q := by
  have hq32 : lv.q < 2 ^ 32 :=
    lt_of_lt_of_le h.2.2.2 (Nat.pow_le_pow_right (by decide) (by have := LmsType.h_le h.1; omega))
  simp only [signLeaf, LmsType.sign, List.cons_append, concatBytes_cons]
  exact readU32_u32str_append _ hq32 _

end HssLevel

/-- **HSS signature parsing and the chain of verifications.** After any prefix `A`, the parts
of an honest signature over the levels `lv :: rest` split into `rest.length` (signature, public
key) pairs and a last signature; verifying the pairs from `lv`'s public key reaches a key under
which the last signature verifies the message; the signatures carry the levels' leaves. -/
theorem splitHss_hssBody (message : ByteArray) :
    ∀ (rest : List HssLevel) (lv : HssLevel) (A : ByteArray), (∀ l ∈ lv :: rest, l.WellFormed) →
      ∃ pairs last key,
        splitHss (A ++ concatBytes (hssBody ((lv :: rest).map fun l => (l, l.tree)) message))
          rest.length A.size = some (pairs, last) ∧
        pairs.foldl hssStep (some (lv.publicKey lv.tree)) = some key ∧
        lmsVerify key message last = true ∧
        (pairs.map Prod.fst ++ [last]).map (readU32 · 0) = (lv :: rest).map (some ·.q) := by
  -- Induction on the levels below `lv`: each step reads one signature and one public key by
  -- their type codes, and the signature verifies the key (`lmsVerify_signLeaf`).
  intro rest
  induction rest with
  | nil =>
    intro lv A hwf
    have hlv := hwf lv (by simp)
    set s := lv.signLeaf lv.tree message with hsdef
    refine ⟨[], s, lv.publicKey lv.tree, ?_, rfl, HssLevel.lmsVerify_signLeaf hlv message, ?_⟩
    swap
    · simp [hsdef, HssLevel.readU32_signLeaf hlv]
    have hsig : A ++ concatBytes (hssBody ([lv].map fun l => (l, l.tree)) message) =
        A ++ (s ++ ByteArray.empty) := by
      simp [hssBody, hsdef]
    rw [hsig, List.length_nil, splitHss, extract_append_size_size,
      HssLevel.lmsSignatureLength?_signLeaf hlv]
    simp [ByteArray.size_append, ByteArray.append_empty]
    rfl
  | cons next rest ih =>
    intro lv A hwf
    have hlv := hwf lv (by simp)
    have hnext := hwf next (by simp)
    obtain ⟨pairs, last, key, hsplit, hfold, hver, hleaves⟩ := ih next
      (A ++ lv.signLeaf lv.tree (next.publicKey next.tree) ++ next.publicKey next.tree)
      (fun l hl => hwf l (List.mem_cons_of_mem _ hl))
    have hstep : hssStep (some (lv.publicKey lv.tree))
        (lv.signLeaf lv.tree (next.publicKey next.tree), next.publicKey next.tree) =
          some (next.publicKey next.tree) := by
      unfold hssStep
      rw [Option.bind_some, HssLevel.lmsVerify_signLeaf hlv]
      simp
    have hlenS := HssLevel.lmsSignatureLength?_signLeaf hlv (next.publicKey next.tree)
    have hlenP := HssLevel.lmsPublicKeyLength?_publicKey hnext
    have hbody : hssBody ((lv :: next :: rest).map fun l => (l, l.tree)) message =
        (lv.signLeaf lv.tree (next.publicKey next.tree) ++ next.publicKey next.tree) ::
          hssBody ((next :: rest).map fun l => (l, l.tree)) message := by
      simp only [List.map_cons]
      rw [hssBody]
    have hq := HssLevel.readU32_signLeaf hlv lv.tree (next.publicKey next.tree)
    rw [hbody, concatBytes_cons]
    -- From here on the signature, public key and rest are opaque byte strings.
    generalize next.publicKey next.tree = pub at *
    generalize lv.signLeaf lv.tree pub = s at *
    generalize concatBytes (hssBody ((next :: rest).map fun l => (l, l.tree)) message) = B at *
    refine ⟨(s, pub) :: pairs, last, key, ?_, ?_, hver, ?_⟩
    · have hs1 : A ++ (s ++ pub ++ B) = A ++ (s ++ (pub ++ B)) := by
        simp [ByteArray.append_assoc]
      have hs2 : A ++ (s ++ pub ++ B) = (A ++ s) ++ (pub ++ B) := by
        simp [ByteArray.append_assoc]
      have hs3 : A ++ (s ++ pub ++ B) = (A ++ s ++ pub) ++ B := by
        simp [ByteArray.append_assoc]
      generalize hsig : A ++ (s ++ pub ++ B) = sig at hs1 hs2 hs3 ⊢
      have e1 : sig.extract A.size sig.size = s ++ (pub ++ B) := by
        rw [hs1]; exact extract_append_size_size _ _
      have e2 : sig.extract (A.size + s.size) sig.size = pub ++ B := by
        rw [hs2, ← ByteArray.size_append]; exact extract_append_size_size _ _
      have e3 : sig.extract A.size (A.size + s.size) = s := by
        have h := ByteArray.extract_append_size_add (a := A) (b := s ++ (pub ++ B)) (i := 0)
          (j := s.size)
        rw [Nat.add_zero] at h
        rw [hs1, h]
        exact ByteArray.extract_append_eq_left rfl
      have e4 : sig.extract (A.size + s.size) (A.size + s.size + pub.size) = pub := by
        have h := ByteArray.extract_append_size_add (a := A ++ s) (b := pub ++ B) (i := 0)
          (j := pub.size)
        rw [Nat.add_zero, ByteArray.size_append] at h
        rw [hs2, h]
        exact ByteArray.extract_append_eq_left rfl
      have hsz : ¬ A.size + s.size + pub.size > sig.size := by
        rw [hs3]; simp [ByteArray.size_append]
      have hoff : (A ++ s ++ pub).size = A.size + s.size + pub.size := by
        simp [ByteArray.size_append]
      rw [hoff, ← hs3] at hsplit
      rw [List.length_cons, splitHss]
      simp only [e1, hlenS, e2, hlenP, hsz, hsplit, e3, e4, Option.bind_eq_bind, Option.bind_some,
        ↓reduceIte]
    · rw [List.foldl_cons, hstep]
      exact hfold
    · rw [List.map_cons, List.cons_append, List.map_cons, hleaves, hq]
      rfl

/-- **HSS correctness.** For one to eight well-formed levels (known types, 16-byte identifiers,
leaves inside their trees) and every message, the HSS signature verifies (Algorithm 10) under
the HSS public key. -/
theorem hssVerify_sign (levels : List HssLevel) (hne : levels ≠ []) (hlen : levels.length ≤ 8)
    (hwf : ∀ lv ∈ levels, lv.WellFormed) (message : ByteArray) :
    hssVerify (hssPublicKey levels) message (hssSign levels message) = true := by
  -- Read `L` and `Nspk`, then split the body with `splitHss_hssBody` after `u32str(L - 1)`.
  obtain ⟨lv, rest, rfl⟩ := List.exists_cons_of_ne_nil hne
  have hlen' : rest.length + 1 < 2 ^ 32 := by simp at hlen; omega
  obtain ⟨pairs, last, key, hsplit, hfold, hver, -⟩ :=
    splitHss_hssBody message rest lv (u32str rest.length) hwf
  have hsign : hssSign (lv :: rest) message = u32str rest.length ++
      concatBytes (hssBody ((lv :: rest).map fun l => (l, l.tree)) message) := by
    simp only [hssSign, List.length_cons, Nat.add_sub_cancel, concatBytes_cons]
  have hpk : hssPublicKey (lv :: rest) = u32str (rest.length + 1) ++ lv.publicKey lv.tree := by
    simp only [hssPublicKey, List.length_cons]
  rw [hsign, hpk]
  generalize lv.publicKey lv.tree = top at *
  generalize concatBytes (hssBody ((lv :: rest).map fun l => (l, l.tree)) message) = body at *
  have htop : (u32str (rest.length + 1) ++ top).extract 4
      (u32str (rest.length + 1) ++ top).size = top := extract_append_size_size _ _
  rw [size_u32str] at hsplit
  have h8 : ¬ (rest.length + 1 > 8 ∨ rest.length + 1 ≠ rest.length + 1) := by
    simp at hlen; omega
  unfold hssVerify
  rw [readU32_u32str_append _ hlen' _, readU32_u32str_append _ (by omega) _]
  simp only [h8, ↓reduceIte, hsplit, htop, hfold]
  exact hver

end LMS
