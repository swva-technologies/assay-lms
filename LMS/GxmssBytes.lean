/-
Copyright (c) 2026 swva-technologies. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import LMS.Gxmss
public import LMS.Correctness
public import VCVio.CryptoFoundations.MerkleTree.Addressed.NatIndexed.Climb

/-!
# The byte functions compute LMS as generalized XMSS

The functions that reproduce the test vectors (`LmsType.tree`, `LmsType.sign`, `lmsVerify`)
compute `LMS.Gxmss.scheme`, for every LMS type and LM-OTS type with the same hash function:

* `toBytes_chain`: the generalized scheme's chains are the LM-OTS chains;
* `toBytes_merkleRoot`, `toBytes_authPath`: its Merkle tree is the LMS tree, node by node;
* `publicKeyBytes_eq`, `signatureBytes_eq`: key generation and signing encode the generalized
  scheme's public key and signature;
* `verify_of_lmsVerify`: a signature that `lmsVerify` accepts at leaf `q` under an encoded
  public key is the encoding of a signature that the generalized scheme accepts at epoch `q`.
-/

@[expose] public section

namespace LMS.Gxmss

open IncomparableEncoding VCVio.Algorithms

/-! ## Byte strings of fixed length -/

@[simp] theorem size_toBytes {k : Nat} (x : Vector UInt8 k) : (toBytes x).size = k := by
  simp [toBytes, ByteArray.size]

theorem toBytes_ofBytes {k : Nat} (b : ByteArray) (h : b.size = k) : toBytes (ofBytes k b) = b := by
  obtain ⟨arr⟩ := b
  simp only [toBytes, ofBytes, ByteArray.mk.injEq]
  apply Array.ext
  · simpa [ByteArray.size] using h.symm
  · intro i h1 h2
    simp [ByteArray.get!, Array.getElem!_eq_getD, Array.getD, h2]

@[simp] theorem ofBytes_toBytes {k : Nat} (x : Vector UInt8 k) : ofBytes k (toBytes x) = x := by
  ext i hi
  simp [ofBytes, toBytes, ByteArray.get!]

theorem toBytes_injective {k : Nat} : Function.Injective (toBytes (k := k)) := by
  intro x y h
  rw [← ofBytes_toBytes x, h, ofBytes_toBytes]

/-! ## Chains -/

/-- An LMS type and an LM-OTS type of the tables, with the same hash function (RFC 8554 § 5.1
asks the LM-OTS and LMS hashes to agree; RFC 9858 keeps that for its types). -/
structure Compatible (lms : LmsType) (ots : OtsType) : Prop where
  lms_mem : lms ∈ lmsTypes
  ots_mem : ots ∈ otsTypes
  hash_eq : ots.hash = lms.hash

variable {lms : LmsType} {ots : OtsType}

theorem Compatible.n_eq (hc : Compatible lms ots) : ots.n = lms.m := by
  simp [OtsType.n, LmsType.m, hc.hash_eq]

theorem Compatible.size_chainStep (hc : Compatible lms ots) (ident : ByteArray) (q i j : Nat)
    (v : ByteArray) : (ots.chainStep ident q i j v).size = lms.m := by
  simp [OtsType.chainStep, ← hc.n_eq, OtsType.n]

/-- The chains of the generalized scheme are the LM-OTS chains: chain label `i` is LMS chain
`chainOrder i`, and position `j` hashes with `u8str(j)`. -/
theorem toBytes_chain (hc : Compatible lms ots) (pp : Ident) (e : Fin (2 ^ lms.h))
    (i : Fin (width ots)) (k s : Nat) (x : Hash lms) (hks : k + s ≤ 2 ^ ots.w - 1) :
    toBytes ((hashInstance lms ots).chain pp e i k s x) =
      IndexedChain.chain (ots.chainStep (toBytes pp) e (chainOrder _ _ i)) k s (toBytes x) := by
  induction s with
  | zero => rfl
  | succ s ih =>
    rw [GXMSS.HashInstance.chain_succ _ _ _ _ _ _ _ hks, IndexedChain.chain_succ,
      ← ih (by omega)]
    exact toBytes_ofBytes _ (hc.size_chainStep _ _ _ _ _)

/-! ## The Merkle tree -/

theorem Compatible.size_privateElement (hc : Compatible lms ots) (ident seed : ByteArray)
    (q i : Nat) : (ots.privateElement ident seed q i).size = lms.m := by
  simp [OtsType.privateElement, ← hc.n_eq, OtsType.n]

theorem identOf_padIdent (hc : Compatible lms ots) (ident : Ident) :
    identOf lms (padIdent lms ident) = ident := by
  have hm : 16 ≤ lms.m := by
    have := hc.lms_mem
    simp only [lmsTypes, List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h |
      h <;> subst h <;> decide
  ext i hi
  simp [identOf, padIdent, hi, show i < lms.m by omega]

/-- The leaf hash of the generalized scheme on chain ends `xs`. -/
theorem leafHash_eq (pp : Ident) (q : Fin (2 ^ lms.h)) (xs : Fin (width ots) → Hash lms) :
    (hashInstance lms ots).leafHash pp q xs = ofBytes lms.m (lms.leafHash (toBytes pp)
      (2 ^ lms.h + q) (publicHash ots (toBytes pp) q
        ((List.ofFn fun k => xs (chainOrder _ _ k)).map toBytes))) := rfl

/-- The pair hash of the generalized scheme at level `z + 1`. -/
theorem nodeHash_eq (pp : Ident) (z : Nat) (hz : z + 1 < lms.h + 1) (t : Fin (2 ^ lms.h))
    (l r : Hash lms) :
    (hashInstance lms ots).nodeHash pp ⟨z + 1, hz⟩ t l r = ofBytes lms.m
      (lms.interiorHash (toBytes pp) (2 ^ (lms.h - (z + 1)) + t) (toBytes l) (toBytes r)) := rfl

/-- The chain starts that the keyed function derives at identifier `pp` from `SEED`. -/
abbrev startsOf (lms : LmsType) (ots : OtsType) (key : Key lms) (pp : Ident) :
    Fin (2 ^ lms.h) → Fin (width ots) → Hash lms :=
  GXMSS.PRFDerived.starts (prfEval lms ots) (interpretation lms) key pp

/-- The hashed leaf of the generalized scheme at epoch `q` is the LMS leaf `T[2^h + q]` of the
private key that `SEED` derives (Appendix A). -/
theorem toBytes_leafHash (hc : Compatible lms ots) (key : Key lms) (pp : Ident)
    (q : Fin (2 ^ lms.h)) :
    toBytes ((hashInstance lms ots).leafHash pp q
      (GXMSS.endpoints (hashInstance lms ots) pp (startsOf lms ots key pp) q)) =
      lms.leafOf ots (toBytes pp) (toBytes key.2) q := by
  rw [leafHash_eq, toBytes_ofBytes _ (by simp [LmsType.leafHash, LmsType.m])]
  simp only [LmsType.leafOf, OtsType.publicK, publicHash]
  congr 4
  apply List.ext_getElem
  · simp [OtsType.privateKey, OtsType.p, OtsType.checksumWidth_eq hc.ots_mem]
  intro k h1 h2
  simp only [List.getElem_map, List.getElem_ofFn, List.getElem_zipIdx, OtsType.privateKey,
    List.getElem_range, GXMSS.endpoints, startsOf, GXMSS.PRFDerived.starts, prfEval,
    interpretation, id]
  rw [toBytes_chain hc _ _ _ _ _ _ (by omega), toBytes_ofBytes _ (hc.size_privateElement _ _ _ _)]
  simp

/-- The chain ends of every leaf, derived from the key at identifier `pp`. -/
noncomputable abbrev endsOf (lms : LmsType) (ots : OtsType) (key : Key lms) (pp : Ident) :
    Fin (2 ^ lms.h) → Fin (width ots) → Hash lms :=
  GXMSS.endpoints (hashInstance lms ots) pp (startsOf lms ots key pp)

/-- Every node of the generalized scheme's tree is the LMS node: the root of the subtree of
height `z` at index `t` is `T[2^(h - z) + t]`. -/
theorem toBytes_merkleRoot (hc : Compatible lms ots) (key : Key lms) (pp : Ident) :
    ∀ z t, z ≤ lms.h → t < 2 ^ (lms.h - z) →
      toBytes (PerfectMerkleTree.merkleRoot
        ((hashInstance lms ots).leafExtension pp (endsOf lms ots key pp))
        ((hashInstance lms ots).nodeExtension pp) z t) =
      lms.node (toBytes pp) (lms.leafOf ots (toBytes pp) (toBytes key.2)) z t := by
  intro z
  induction z with
  | zero =>
    intro t _ ht
    have ht' : t < 2 ^ lms.h := by simpa using ht
    rw [PerfectMerkleTree.merkleRoot_zero]
    simp only [GXMSS.HashInstance.leafExtension, ht', ↓reduceDIte]
    exact toBytes_leafHash hc key pp ⟨t, ht'⟩
  | succ z ih =>
    intro t hz ht
    have ht' : t < 2 ^ lms.h :=
      lt_of_lt_of_le ht (Nat.pow_le_pow_right (by norm_num) (by omega))
    have hpow : 2 ^ (lms.h - z) = 2 * 2 ^ (lms.h - (z + 1)) := by
      rw [← pow_succ']; congr 1; omega
    rw [PerfectMerkleTree.merkleRoot_succ]
    simp only [GXMSS.HashInstance.nodeExtension, show z + 1 < lms.h + 1 by omega, ht',
      ↓reduceDIte]
    rw [nodeHash_eq pp z (by omega) ⟨t, ht'⟩, toBytes_ofBytes _ (by simp [LmsType.interiorHash,
        LmsType.m]),
      ih (2 * t) (by omega) (by omega), ih (2 * t + 1) (by omega) (by omega)]
    simp only [LmsType.node, Nat.sub_sub]

/-! ## Key generation -/

variable (lms ots) in
/-- The LMS public key `u32str(type) || u32str(otstype) || I || T[1]` of a key `(I, SEED)`,
computed by the executable tree. -/
def publicKeyOf (key : Key lms) : ByteArray :=
  lms.publicKey ots (toBytes key.1) (lms.root (lms.tree ots (toBytes key.1) (toBytes key.2)))

variable (lms ots) in
/-- The byte encoding of a public key of the generalized scheme. -/
def encodePublicKey (pk : GXMSS.PublicKey Ident (Hash lms)) : ByteArray :=
  lms.publicKey ots (toBytes pk.seed) (toBytes pk.root)

/-- Key generation: the executable public key of `(I, SEED)` encodes the generalized scheme's
public key of the same key. -/
theorem publicKeyOf_eq (hc : Compatible lms ots) (key : Key lms) :
    publicKeyOf lms ots key = encodePublicKey lms ots
      (GXMSS.PRFDerived.keys (hashInstance lms ots) (prfEval lms ots) (interpretation lms)
        key).1 := by
  have hpp : GXMSS.PRFDerived.publicSeed (prfEval lms ots) (interpretation lms) key = key.1 :=
    identOf_padIdent hc key.1
  simp only [publicKeyOf, encodePublicKey, GXMSS.PRFDerived.keys, GXMSS.keys, hpp]
  congr 1
  rw [LmsType.root_tree, GXMSS.HashInstance.merkleRoot,
    toBytes_merkleRoot hc key key.1 lms.h 0 le_rfl (by simp)]

/-! ## Signing -/

/-- Entry `z` of the generalized scheme's authentication path of leaf `q` is the LMS node
`⌊q / 2^z⌋ xor 1` of level `z`. -/
theorem toBytes_authPath (hc : Compatible lms ots) (key : Key lms) (pp : Ident)
    (q : Fin (2 ^ lms.h)) (z : Fin lms.h) :
    toBytes ((hashInstance lms ots).authPath pp (endsOf lms ots key pp) q z) =
      lms.node (toBytes pp) (lms.leafOf ots (toBytes pp) (toBytes key.2)) z
        ((q.val / 2 ^ z.val) ^^^ 1) := by
  have hdiv : q.val / 2 ^ z.val < 2 ^ (lms.h - z.val) := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add,
      show lms.h - z.val + z.val = lms.h by omega]
    exact q.isLt
  have hone : 1 < 2 ^ (lms.h - z.val) := Nat.one_lt_two_pow (by omega)
  simp only [GXMSS.HashInstance.authPath]
  rw [PerfectMerkleTree.authPath_getElem_eq_merkleRoot _ _ _ _ _ z.isLt,
    toBytes_merkleRoot hc key pp z _ z.isLt.le
      (by rw [PerfectMerkleTree.sibling_eq_xor]; exact Nat.xor_lt_two_pow hdiv hone),
    PerfectMerkleTree.sibling_eq_xor]
  rfl

/-- The signature of the generalized scheme's signatures. -/
abbrev Sig (lms : LmsType) (ots : OtsType) :=
  GXMSS.Signature (Hash lms) (Hash lms) lms.h (width ots)

variable (lms ots) in
/-- The LMS signature at leaf `q`: `u32str(q) || u32str(otstype) || C || y[0] || ... || y[p-1] ||
u32str(type) || path[0] || ... || path[h-1]`, with `y[k]` the chain value of label
`chainOrder k`. -/
def encodeSignature (q : Fin (2 ^ lms.h)) (s : Sig lms ots) : ByteArray :=
  concatBytes ([u32str q, concatBytes ([u32str ots.code, toBytes s.randomizer] ++
      List.ofFn fun k => toBytes (s.ots (chainOrder _ _ k))), u32str lms.code] ++
    List.ofFn fun z => toBytes (s.path z))

variable (lms ots) in
/-- The executable LMS signature at leaf `q` of a key `(I, SEED)`, with the randomizer `C` that
`SEED` derives. -/
def signatureOf (key : Key lms) (q : Fin (2 ^ lms.h)) (message : ByteArray) : ByteArray :=
  lms.sign ots (toBytes key.1) (toBytes key.2) (lms.tree ots (toBytes key.1) (toBytes key.2)) q
    (ots.randomizer (toBytes key.1) (toBytes key.2) q) message

theorem Compatible.size_randomizer (hc : Compatible lms ots) (ident seed : ByteArray) (q : Nat) :
    (ots.randomizer ident seed q).size = lms.m := by
  simp [OtsType.randomizer, ← hc.n_eq, OtsType.n]

/-- Signing: the generalized scheme signs at epoch `q` (in its one attempt), and the executable
LMS signature at leaf `q` encodes its signature. -/
theorem run_output_eq (hc : Compatible lms ots) (key : Key lms) (q : Fin (2 ^ lms.h))
    (message : ByteArray) :
    Option.map (encodeSignature lms ots q) (GXMSS.PRFDerived.run (hashInstance lms ots)
      (encoding lms ots) (prfEval lms ots) (interpretation lms) 1 key q message).output =
      some (signatureOf lms ots key q message) := by
  have hpp : GXMSS.PRFDerived.publicSeed (prfEval lms ots) (interpretation lms) key = key.1 :=
    identOf_padIdent hc key.1
  simp only [GXMSS.PRFDerived.run, GXMSS.PRFDerived.retryRandomizers, List.ofFn_succ,
    List.ofFn_zero, GXMSS.PRFDerived.signResult_cons, GXMSS.PRFDerived.transientCore,
    GXMSS.keys, hpp]
  set c := (interpretation lms).retryRandomizer
    (prfEval lms ots key (GXMSS.PRFDerived.Query.retry key.1 q message ↑(0 : Fin 1))) with hcdef
  have hc' : toBytes c = ots.randomizer (toBytes key.1) (toBytes key.2) q :=
    toBytes_ofBytes _ (hc.size_randomizer _ _ _)
  have henc : (encoding lms ots).encode key.1 message c q = some (Winternitz.word
      (ots.payload (ots.messageHash (toBytes key.1) q (toBytes c) message))) := rfl
  rw [henc]
  simp only [FirstSuccess.Result.output, Option.map_some, Option.some.injEq,
    GXMSS.signatureOfWord, encodeSignature, signatureOf, LmsType.sign, OtsType.sign]
  rw [hc']
  have hpath : (List.ofFn fun z => toBytes ((hashInstance lms ots).authPath key.1
      (endsOf lms ots key key.1) q z)) = lms.path (lms.tree ots (toBytes key.1) (toBytes key.2)) q := by
    rw [LmsType.path_tree _ _ _ _ _ q.isLt]
    apply List.ext_getElem
    · simp
    intro z h1 h2
    simp only [List.getElem_ofFn, List.getElem_map, List.getElem_range, Nat.zero_add]
    exact toBytes_authPath hc key key.1 q ⟨z, by simpa using h1⟩
  have hQ : (ots.messageHash (toBytes key.1) q
      (ots.randomizer (toBytes key.1) (toBytes key.2) q) message).size = ots.n := by
    simp [OtsType.messageHash, OtsType.n]
  rw [OtsType.digits_eq_word hc.ots_mem _ hQ]
  rw [hpath]
  congr 4
  · congr 2
    apply List.ext_getElem
    · simp [OtsType.privateKey, OtsType.p, OtsType.checksumWidth_eq hc.ots_mem]
    intro k h1 h2
    simp only [List.getElem_ofFn, List.getElem_map, List.getElem_zipIdx, List.getElem_zip,
      OtsType.privateKey, List.getElem_range, GXMSS.PRFDerived.starts, prfEval, interpretation, id]
    rw [toBytes_chain hc _ _ _ _ _ _ (by omega), toBytes_ofBytes _ (hc.size_privateElement _ _ _ _)]
    simp

/-! ## Verification -/

/-- What a root candidate tells about the signature: its leaf index, its type codes and length,
and the climb from the leaf of the LM-OTS candidate. -/
theorem candidate_eq_some (key : LmsPublicKey) (message sig r : ByteArray)
    (h : key.candidate message sig = some r) :
    ∃ q kc, readU32 sig 0 = some q ∧ readU32 sig 4 = some key.ots.code ∧
      readU32 sig (4 + key.ots.signatureBytes) = some key.lms.code ∧ q < 2 ^ key.lms.h ∧
      sig.size = key.lms.signatureBytes key.ots ∧
      key.ots.candidate key.ident q (sig.extract 4 (4 + key.ots.signatureBytes)) message =
        some kc ∧
      r = key.lms.climb key.ident (2 ^ key.lms.h + q)
        (key.lms.leafHash key.ident (2 ^ key.lms.h + q) kc)
        ((List.range key.lms.h).map fun i =>
          sig.extract (4 + key.ots.signatureBytes + 4 + key.lms.m * i)
            (4 + key.ots.signatureBytes + 4 + key.lms.m * (i + 1))) := by
  unfold LmsPublicKey.candidate at h
  rcases hq : readU32 sig 0 with _ | q <;> simp only [hq] at h
  · cases h
  rcases h4 : readU32 sig 4 with _ | oc <;> simp only [h4] at h
  · cases h
  by_cases hoc : oc = key.ots.code
  swap
  · simp [hoc] at h
  subst hoc
  rcases hl : readU32 sig (4 + key.ots.signatureBytes) with _ | lc <;> simp only [hl] at h
  · simp at h
  by_cases hlc : lc = key.lms.code
  swap
  · simp [hlc] at h
  subst hlc
  by_cases hqh : 2 ^ key.lms.h ≤ q
  · simp [hqh] at h
  by_cases hsz : sig.size = key.lms.signatureBytes key.ots
  swap
  · simp [hsz] at h
  rcases hk : key.ots.candidate key.ident q (sig.extract 4 (4 + key.ots.signatureBytes)) message
    with _ | kc
  · simp [hqh, hsz, hk] at h
  simp [hqh, hsz, hk] at h
  exact ⟨q, kc, rfl, rfl, rfl, by omega, hsz, hk, h.symm⟩

variable (lms ots) in
/-- The signature of the generalized scheme that a byte string carries, read at the offsets of
an LMS signature: `C`, the chain values `y[k]` (chain label `chainOrder k`), and the path. -/
def readSignature (raw : ByteArray) : Sig lms ots :=
  let osig := raw.extract 4 (4 + ots.signatureBytes)
  { randomizer := ofBytes lms.m (osig.extract 4 (4 + ots.n))
    ots := fun i => ofBytes lms.m (osig.extract (4 + ots.n + ots.n * chainOrder _ _ i)
      (4 + ots.n + ots.n * (chainOrder _ _ i + 1)))
    path := fun z => ofBytes lms.m (raw.extract (8 + ots.signatureBytes + lms.m * z)
      (8 + ots.signatureBytes + lms.m * (z + 1))) }

/-- The generalized scheme's chain count is LM-OTS's `p`. -/
theorem Compatible.width_eq (hc : Compatible lms ots) : width ots = ots.p := by
  simp [width, OtsType.p, OtsType.checksumWidth_eq hc.ots_mem]

/-- A byte string with the leaf index `q`, the type codes and the length of an LMS signature is
the encoding of the signature it carries. -/
theorem encodeSignature_readSignature (hc : Compatible lms ots) (raw : ByteArray)
    (q : Fin (2 ^ lms.h)) (hq : readU32 raw 0 = some q.val) (h4 : readU32 raw 4 = some ots.code)
    (hl : readU32 raw (4 + ots.signatureBytes) = some lms.code)
    (hsz : raw.size = lms.signatureBytes ots) :
    encodeSignature lms ots q (readSignature lms ots raw) = raw := by
  have hn := hc.n_eq
  have hw := hc.width_eq
  set osig := raw.extract 4 (4 + ots.signatureBytes) with hosig
  have hosz : osig.size = ots.signatureBytes := by
    simp [hosig, LmsType.signatureBytes] at hsz ⊢; omega
  have hob : ots.signatureBytes = 4 + ots.n + ots.n * width ots := by
    rw [hw]; simp [OtsType.signatureBytes]; ring
  have h4' : osig.extract 0 4 = u32str ots.code := by
    rw [hosig, ByteArray.extract_extract, ← extract_of_readU32 raw 4 _ h4]; congr 1; omega
  have hys : (List.ofFn fun k => toBytes ((readSignature lms ots raw).ots (chainOrder _ _ k))) =
      List.ofFn fun k : Fin (width ots) =>
        osig.extract (4 + ots.n + ots.n * k) (4 + ots.n + ots.n * (k + 1)) := by
    congr 1; funext k
    simp only [readSignature, chainOrder_chainOrder]
    rw [toBytes_ofBytes]
    have := Nat.mul_le_mul_left ots.n (show (k : Nat) + 1 ≤ width ots from k.isLt)
    rw [ByteArray.size_extract, hosz, hob]
    rw [Nat.mul_add ots.n k 1, Nat.mul_one] at this ⊢
    omega
  have hpath : (List.ofFn fun z => toBytes ((readSignature lms ots raw).path z)) =
      List.ofFn fun z : Fin lms.h =>
        raw.extract (8 + ots.signatureBytes + lms.m * z) (8 + ots.signatureBytes + lms.m * (z + 1)) := by
    congr 1; funext z
    simp only [readSignature]
    rw [toBytes_ofBytes]
    have := Nat.mul_le_mul_left lms.m (show (z : Nat) + 1 ≤ lms.h from z.isLt)
    rw [ByteArray.size_extract, hsz, LmsType.signatureBytes, Nat.mul_comm lms.h]
    rw [Nat.mul_add lms.m z 1, Nat.mul_one] at this ⊢
    omega
  have hC : toBytes (readSignature lms ots raw).randomizer = osig.extract 4 (4 + ots.n) := by
    simp only [readSignature]
    rw [toBytes_ofBytes]
    rw [ByteArray.size_extract, hosz, hob]; omega
  simp only [encodeSignature, concatBytes_cons, concatBytes_append, concatBytes_nil, hys, hpath,
    hC, ← h4', ← extract_of_readU32 raw 0 _ hq, ← extract_of_readU32 raw _ _ hl,
    ← extract_eq_concatBytes_ofFn]
  have hO : osig.extract 0 4 ++ osig.extract 4 (4 + ots.n) ++
      osig.extract (4 + ots.n) (4 + ots.n + ots.n * width ots) = osig := by
    rw [← ByteArray.extract_eq_extract_append_extract 4 (by omega) (by omega),
      ← ByteArray.extract_eq_extract_append_extract (4 + ots.n) (by omega) (by omega), ← hob,
      ← hosz, ByteArray.extract_zero_size]
  simp only [ByteArray.append_empty, Nat.zero_add, hO]
  rw [hosig, ← ByteArray.extract_eq_extract_append_extract (4 + ots.signatureBytes) (by omega)
      (by omega), ← ByteArray.extract_eq_extract_append_extract 4 (by omega) (by omega),
    show 4 + ots.signatureBytes + 4 = 8 + ots.signatureBytes by omega,
    ← ByteArray.extract_eq_extract_append_extract (8 + ots.signatureBytes) (by omega) (by omega)]
  have : 8 + ots.signatureBytes + lms.m * lms.h = raw.size := by
    rw [hsz, LmsType.signatureBytes, Nat.mul_comm]; omega
  rw [this, ByteArray.extract_zero_size]

/-- Climbing the generalized scheme's tree from level `z` and index `idx` is the LMS climb from
node `2^(h - z) + idx` (Algorithm 6a, step 3). -/
theorem toBytes_climb (pp : Ident) : ∀ (auth : List (Hash lms)) (z idx : Nat) (v : Hash lms),
    z + auth.length ≤ lms.h → idx < 2 ^ (lms.h - z) →
    toBytes (PerfectMerkleTree.climb (fun y i => (hashInstance lms ots).nodeExtension pp (y + z) i)
      idx v auth) = lms.climb (toBytes pp) (2 ^ (lms.h - z) + idx) (toBytes v) (auth.map toBytes)
  | [], _, _, _, _, _ => rfl
  | a :: rest, z, idx, v, hlen, hidx => by
    simp only [List.length_cons] at hlen
    have hpow : 2 ^ (lms.h - z) = 2 * 2 ^ (lms.h - (z + 1)) := by
      rw [← pow_succ']; congr 1; omega
    have hhalf : idx / 2 < 2 ^ (lms.h - (z + 1)) := by omega
    have hlt : idx / 2 < 2 ^ lms.h :=
      lt_of_lt_of_le hhalf (Nat.pow_le_pow_right (by norm_num) (by omega))
    rw [show a :: rest = [a] ++ rest from rfl, PerfectMerkleTree.climb_append,
      show [a] = [] ++ [a] from rfl, PerfectMerkleTree.climb_concat]
    have hfun : (fun y i => (fun y i => (hashInstance lms ots).nodeExtension pp (y + z) i)
        (y + ([] ++ [a]).length) i) =
        fun y i => (hashInstance lms ots).nodeExtension pp (y + (z + 1)) i := by
      funext y i; simp only [List.nil_append, List.length_singleton]; congr 1; omega
    have climb_nil : ∀ (nh : ℕ → ℕ → Hash lms → Hash lms → Hash lms) (idx : ℕ) (v : Hash lms),
        PerfectMerkleTree.climb nh idx v [] = v := fun _ _ _ => rfl
    rw [hfun]
    simp only [List.nil_append, List.length_singleton, List.length_nil, pow_one, pow_zero,
      Nat.div_one, Nat.zero_add, climb_nil]
    rw [toBytes_climb pp rest (z + 1) _ _ (by omega) hhalf]
    simp only [List.cons_append, List.map_cons, LmsType.climb]
    have hr : (2 ^ (lms.h - z) + idx) / 2 = 2 ^ (lms.h - (z + 1)) + idx / 2 := by omega
    have hm : (2 ^ (lms.h - z) + idx) % 2 = idx % 2 := by omega
    rw [hr, hm, Nat.add_comm 1 z, List.nil_append]
    have hz : z + 1 < lms.h + 1 := by omega
    have hsize : ∀ l r : Hash lms, toBytes ((hashInstance lms ots).nodeExtension pp (z + 1)
        (idx / 2) l r) = lms.interiorHash (toBytes pp) (2 ^ (lms.h - (z + 1)) + idx / 2)
          (toBytes l) (toBytes r) := by
      intro l r
      simp only [GXMSS.HashInstance.nodeExtension, hz, hlt, ↓reduceDIte]
      rw [nodeHash_eq pp z hz ⟨idx / 2, hlt⟩, toBytes_ofBytes _ (by simp [LmsType.interiorHash,
        LmsType.m])]
    congr 1
    rcases Nat.mod_two_eq_zero_or_one idx with h | h <;> simp [h, hsize]

/-- The randomizer read from a signature is its bytes `C`. -/
theorem toBytes_randomizer_read (hc : Compatible lms ots) (raw : ByteArray)
    (hsz : raw.size = lms.signatureBytes ots) :
    toBytes (readSignature lms ots raw).randomizer =
      (raw.extract 4 (4 + ots.signatureBytes)).extract 4 (4 + ots.n) := by
  simp only [readSignature]
  rw [toBytes_ofBytes]
  simp only [ByteArray.size_extract, hsz, LmsType.signatureBytes, OtsType.signatureBytes,
    ← hc.n_eq]
  have : ots.n ≤ ots.n * (ots.p + 1) := Nat.le_mul_of_pos_right _ (by omega)
  omega

/-- The chain value of label `chainOrder k` read from a signature is its bytes `y[k]`. -/
theorem toBytes_ots_read (hc : Compatible lms ots) (raw : ByteArray)
    (hsz : raw.size = lms.signatureBytes ots) (k : Fin (width ots)) :
    toBytes ((readSignature lms ots raw).ots (chainOrder _ _ k)) =
      (raw.extract 4 (4 + ots.signatureBytes)).extract (4 + ots.n * (k + 1))
        (4 + ots.n * (k + 2)) := by
  simp only [readSignature, chainOrder_chainOrder]
  rw [toBytes_ofBytes]
  · congr 1 <;> simp only [Nat.mul_add, Nat.mul_one] <;> omega
  have := Nat.mul_le_mul_left ots.n (show (k : Nat) + 1 ≤ ots.p from hc.width_eq ▸ k.isLt)
  simp only [ByteArray.size_extract, hsz, LmsType.signatureBytes, OtsType.signatureBytes,
    ← hc.n_eq]
  rw [Nat.mul_add ots.n k 1, Nat.mul_one, Nat.mul_add ots.n ots.p 1] at *
  omega

/-- Path entry `z` read from a signature is its bytes `path[z]`. -/
theorem toBytes_path_read (raw : ByteArray)
    (hsz : raw.size = lms.signatureBytes ots) (z : Fin lms.h) :
    toBytes ((readSignature lms ots raw).path z) =
      raw.extract (4 + ots.signatureBytes + 4 + lms.m * z)
        (4 + ots.signatureBytes + 4 + lms.m * (z + 1)) := by
  simp only [readSignature]
  rw [toBytes_ofBytes]
  · congr 1 <;> omega
  have := Nat.mul_le_mul_left lms.m (show (z : Nat) + 1 ≤ lms.h from z.isLt)
  rw [ByteArray.size_extract, hsz, LmsType.signatureBytes, Nat.mul_comm lms.h]
  rw [Nat.mul_add lms.m z 1, Nat.mul_one] at this ⊢
  omega

/-- Verification: a signature that the executable LMS verifier accepts at leaf `q` under the
encoding of a public key of the generalized scheme is the encoding of a signature that the
generalized scheme accepts at epoch `q`. -/
theorem verify_of_lmsVerify (hc : Compatible lms ots) (pk : GXMSS.PublicKey Ident (Hash lms))
    (q : Fin (2 ^ lms.h)) (message raw : ByteArray)
    (hv : lmsVerify (encodePublicKey lms ots pk) message raw = true)
    (hq : readU32 raw 0 = some q.val) :
    raw = encodeSignature lms ots q (readSignature lms ots raw) ∧
      GXMSS.verify (hashInstance lms ots) (encoding lms ots) pk q message
        (readSignature lms ots raw) = true := by
  rw [lmsVerify, encodePublicKey, LmsType.parse?_publicKey hc.lms_mem hc.ots_mem _ _ (size_toBytes _)
    (size_toBytes _)] at hv
  simp only at hv
  rcases hcand : LmsPublicKey.candidate ⟨lms, ots, toBytes pk.seed, toBytes pk.root⟩ message raw
    with _ | r
  · simp [hcand] at hv
  simp only [hcand, beq_iff_eq] at hv
  obtain ⟨q', kc, hq', h4, hl, hqh, hsz, hk, hr⟩ := candidate_eq_some _ _ _ _ hcand
  obtain rfl : q' = q.val := Option.some.inj (hq'.symm.trans hq)
  simp only at h4 hl hqh hsz hk hr
  refine ⟨(encodeSignature_readSignature hc raw q hq h4 hl hsz).symm, ?_⟩
  set sig := readSignature lms ots raw with hsig
  have henc : (encoding lms ots).encode pk.seed message sig.randomizer q = some (Winternitz.word
      (ots.payload (ots.messageHash (toBytes pk.seed) q (toBytes sig.randomizer) message))) := rfl
  simp only [GXMSS.verify, henc, decide_eq_true_eq]
  apply toBytes_injective
  rw [GXMSS.HashInstance.recoverRoot]
  have hcl := toBytes_climb (ots := ots) pk.seed (List.ofFn sig.path) 0 q
    ((hashInstance lms ots).leafHash pk.seed q fun i => (hashInstance lms ots).chain pk.seed q i
      (Winternitz.word (ots.payload (ots.messageHash (toBytes pk.seed) q (toBytes sig.randomizer)
        message)) i) (2 ^ ots.w - 1 - (Winternitz.word (ots.payload (ots.messageHash
          (toBytes pk.seed) q (toBytes sig.randomizer) message)) i).val) (sig.ots i))
    (by simp) (by simp)
  simp only [Nat.add_zero, Nat.sub_zero] at hcl
  rw [hcl, ← hv, hr]
  simp only [OtsType.candidate] at hk
  split_ifs at hk with hk1 hk2
  obtain rfl := Option.some.inj hk
  congr 1
  · rw [leafHash_eq, toBytes_ofBytes _ (by simp [LmsType.leafHash, LmsType.m])]
    have hQ : (ots.messageHash (toBytes pk.seed) q
        ((raw.extract 4 (4 + ots.signatureBytes)).extract 4 (4 + ots.n)) message).size = ots.n := by
      simp [OtsType.messageHash, OtsType.n]
    simp only [hsig, toBytes_randomizer_read hc raw hsz, OtsType.digits_eq_word hc.ots_mem _ hQ,
      publicHash]
    congr 4
    have hw := hc.width_eq
    apply List.ext_getElem
    · simp [hw]
    intro k h1 h2
    have hk' : k < width ots := by simpa using h1
    simp only [List.getElem_map, List.getElem_ofFn, List.getElem_zipIdx, List.getElem_zip,
      List.getElem_range, Nat.zero_add]
    rw [toBytes_chain hc _ _ _ _ _ _ (by omega), toBytes_ots_read hc raw hsz ⟨k, hk'⟩]
    simp
  · apply List.ext_getElem
    · simp
    intro z h1 h2
    simp only [List.getElem_map, List.getElem_ofFn, List.getElem_range]
    exact toBytes_path_read raw hsz ⟨z, by simpa using h1⟩
end LMS.Gxmss
