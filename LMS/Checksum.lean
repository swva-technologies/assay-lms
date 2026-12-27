/-
Copyright (c) 2026 swva-technologies. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import LMS.Ots
public import LMS.Bytes
public import VCVio.CryptoFoundations.IncomparableEncoding.Winternitz
import Mathlib.Algebra.BigOperators.Fin

/-!
# The LM-OTS digits as a Winternitz word

RFC 8554 signs the `p = u + v` digits of `Q || Cksm(Q)`: the `u` digits of the message hash `Q`,
then the `v` digits of the checksum, most significant first. VCVio's Winternitz word
(`IncomparableEncoding.Winternitz.word`) is the payload followed by the checksum digits least
significant first. `digits_eq_word` shows that the LMS digit `k` is the word's digit at
`chainOrder k`, which keeps the payload in place and reverses the checksum, at every LM-OTS type.
-/

@[expose] public section

namespace LMS

open IncomparableEncoding

/-- The chain label of LMS chain `i`, and conversely: the payload chains keep their place, and
the `c` checksum chains are reversed. -/
def chainIndex (u c : Nat) (i : Nat) : Nat := if i < u then i else u + (c - 1 - (i - u))

theorem chainIndex_lt {u c i : Nat} (hi : i < u + c) : chainIndex u c i < u + c := by
  unfold chainIndex; split <;> omega

theorem chainIndex_chainIndex {u c i : Nat} (hi : i < u + c) :
    chainIndex u c (chainIndex u c i) = i := by
  simp only [chainIndex]; split_ifs <;> omega

/-- `chainIndex` as a permutation; it is an involution. -/
def chainOrder (u c : Nat) : Equiv.Perm (Fin (u + c)) :=
  Function.Involutive.toPerm (fun i => ⟨chainIndex u c i, chainIndex_lt i.isLt⟩)
    fun i => Fin.ext (chainIndex_chainIndex i.isLt)

@[simp] theorem chainOrder_val (u c : Nat) (i : Fin (u + c)) :
    (chainOrder u c i).val = chainIndex u c i := rfl

@[simp] theorem chainOrder_chainOrder (u c : Nat) (i : Fin (u + c)) :
    chainOrder u c (chainOrder u c i) = i :=
  Fin.ext (by simp [chainIndex_chainIndex i.isLt])

namespace OtsType

variable {t : OtsType}

/-- The Winternitz width of every LM-OTS type is 1, 2, 4 or 8. -/
theorem w_cases (ht : t ∈ otsTypes) : t.w = 1 ∨ t.w = 2 ∨ t.w = 4 ∨ t.w = 8 := by
  simp only [otsTypes, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl <;> decide

/-- The `u` digits of `w` bits cover the `n` bytes of the hash exactly. -/
theorem u_mul_w (ht : t ∈ otsTypes) : t.u * t.w = 8 * t.n := by
  simp only [otsTypes, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl <;> decide

/-- The shifted checksum fills the sixteen bits of `Cksm`. -/
theorem ls_add (ht : t ∈ otsTypes) : t.ls + t.v * t.w = 16 := by
  simp only [otsTypes, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl <;> decide

/-- LMS's checksum length `v` is VCVio's checksum width. -/
theorem checksumWidth_eq (ht : t ∈ otsTypes) :
    Winternitz.checksumWidth t.u t.w = t.v := by
  simp only [otsTypes, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl <;> decide

/-- A digit inside `S` does not read past it. -/
theorem coef_append_left (s r : ByteArray) (i : Nat) (hi : i * t.w / 8 < s.size) :
    t.coef (s ++ r) i = t.coef s i := by
  simp only [coef, Assay.Kat.Bytes.get!_append_left _ _ _ hi]

/-- Digit `u + j` of `Q || R`, for the `n`-byte hash `Q`, is digit `j` of `R`. -/
theorem coef_append_payload (ht : t ∈ otsTypes) (s r : ByteArray) (hs : s.size = t.n) (j : Nat) :
    t.coef (s ++ r) (t.u + j) = t.coef r j := by
  have hu := u_mul_w ht
  have hidx : (t.u + j) * t.w / 8 = s.size + j * t.w / 8 := by
    rcases w_cases ht with h | h | h | h <;> rw [h] at hu ⊢ <;> omega
  have hmod : (t.u + j) % (8 / t.w) = j % (8 / t.w) := by
    rcases w_cases ht with h | h | h | h <;> rw [h] at hu ⊢ <;> omega
  simp only [coef, hidx, hmod, Assay.Kat.Bytes.get!_append_size_add]

/-- Digit `j` of the two bytes `u16str(X)` is bits `16 - w(j+1)` to `16 - wj` of `X`. -/
theorem coef_u16str (ht : t ∈ otsTypes) (x j : Nat) (hx : x < 2 ^ 16) (hj : j * t.w < 16) :
    t.coef (u16str x) j = x / 2 ^ (16 - t.w * (j + 1)) % 2 ^ t.w := by
  have hj' : j < 16 := by rcases w_cases ht with h | h | h | h <;> rw [h] at hj <;> omega
  rcases w_cases ht with h | h | h | h <;> simp only [coef, h] at hj ⊢ <;>
    interval_cases j <;> simp_all [u16str, ByteArray.get!] <;> omega

/-- The `u` digits of the hash `S`, as a Winternitz payload. -/
def payload (t : OtsType) (s : ByteArray) : Codeword t.u (2 ^ t.w) :=
  fun i => ⟨t.coef s i, by simpa [coef] using Nat.mod_lt _ (Nat.two_pow_pos t.w)⟩

theorem coef_le (s : ByteArray) (i : Nat) : t.coef s i ≤ 2 ^ t.w - 1 := by
  have := Nat.mod_lt ((s.get! (i * t.w / 8)).toNat / 2 ^ (8 - (t.w * (i % (8 / t.w)) + t.w)))
    (Nat.two_pow_pos t.w)
  simp only [coef]
  omega

/-- The checksum sum of `Cksm(S)` is VCVio's complement of the payload. -/
theorem checksumSum_eq (ht : t ∈ otsTypes) (s : ByteArray) :
    ((List.range (8 * t.n / t.w)).map fun i => 2 ^ t.w - 1 - t.coef s i).sum =
      Winternitz.complement (t.payload s) := by
  have hw : 0 < t.w := by rcases w_cases ht with h | h | h | h <;> omega
  have hu : 8 * t.n / t.w = t.u := by
    rw [← u_mul_w ht, Nat.mul_div_cancel _ hw]
  -- Each digit is at most `2^w - 1`, so the complements and the digits sum to `u * (2^w - 1)`.
  have hsum : ∀ n, ((List.range n).map fun i => 2 ^ t.w - 1 - t.coef s i).sum +
      ∑ i ∈ Finset.range n, t.coef s i = n * (2 ^ t.w - 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.map_append, List.sum_append, Finset.sum_range_succ]
      have := coef_le (t := t) s n
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      rw [Nat.succ_mul]
      omega
  have hsum := hsum t.u
  have hdigit : Codeword.digitSum (t.payload s) = ∑ i ∈ Finset.range t.u, t.coef s i :=
    Fin.sum_univ_eq_sum_range (t.coef s) t.u
  rw [hu, Winternitz.complement, Winternitz.maximum, hdigit]
  omega

/-- The LMS digits of `S` (those of `Q || Cksm(Q)`) are the digits of the Winternitz word of
its payload, read through `chainOrder`: digit `k` is the word's digit at `chainOrder k`. -/
theorem digits_eq_word (ht : t ∈ otsTypes) (s : ByteArray) (hs : s.size = t.n) :
    t.digits s = List.ofFn (n := t.u + Winternitz.checksumWidth t.u t.w)
      fun k => (Winternitz.word (t.payload s) (chainOrder _ _ k)).val := by
  have hcw := checksumWidth_eq ht
  have hu := u_mul_w ht
  have hls := ls_add ht
  have hw : 0 < t.w := by rcases w_cases ht with h | h | h | h <;> omega
  apply List.ext_getElem
  · simp [digits, p, hcw]
  intro k h1 h2
  simp only [digits, List.getElem_map, List.getElem_range, List.getElem_ofFn]
  by_cases hk : k < t.u
  · have horder : chainOrder t.u (Winternitz.checksumWidth t.u t.w) ⟨k, by simpa using h2⟩ =
        Fin.castAdd _ ⟨k, hk⟩ := Fin.ext (by simp [chainIndex, hk])
    rw [horder, Winternitz.word, Fin.append_left]
    have hlt : k * t.w / 8 < s.size := by
      rw [hs, Nat.div_lt_iff_lt_mul (by norm_num)]
      have := Nat.mul_lt_mul_of_pos_right hk hw
      omega
    rw [coef_append_left _ _ _ hlt]
    rfl
  · obtain ⟨j, rfl⟩ : ∃ j, k = t.u + j := ⟨k - t.u, by omega⟩
    have hj : j < t.v := by
      have : t.u + j < t.u + Winternitz.checksumWidth t.u t.w := by simpa using h2
      omega
    have horder : chainOrder t.u (Winternitz.checksumWidth t.u t.w) ⟨t.u + j, by simpa using h2⟩ =
        Fin.natAdd t.u ⟨t.v - 1 - j, by omega⟩ := Fin.ext (by simp [chainIndex, hcw])
    rw [horder, Winternitz.word, Fin.append_right, coef_append_payload ht _ _ hs, cksm,
      checksumSum_eq ht]
    simp only [Winternitz.checksum]
    have hlt := Winternitz.complement_lt_pow_width hw (t.payload s)
    rw [hcw, ← pow_mul] at hlt
    set x := Winternitz.complement (t.payload s)
    have hx : x * 2 ^ t.ls < 2 ^ 16 := by
      calc x * 2 ^ t.ls < 2 ^ (t.w * t.v) * 2 ^ t.ls :=
            Nat.mul_lt_mul_of_pos_right hlt (Nat.two_pow_pos _)
        _ = 2 ^ 16 := by rw [← pow_add]; congr 1; rw [Nat.mul_comm]; omega
    have hjw : j * t.w < 16 := by
      have := Nat.mul_lt_mul_of_pos_right hj hw
      omega
    rw [coef_u16str ht _ _ hx hjw]
    have hexp : 16 - t.w * (j + 1) = t.w * (t.v - 1 - j) + t.ls := by
      have h1 : t.w * (j + 1) + t.w * (t.v - 1 - j) = t.v * t.w := by
        rw [← Nat.mul_add, Nat.mul_comm]; congr 1; omega
      omega
    rw [hexp, pow_add, Nat.mul_div_mul_right _ _ (Nat.two_pow_pos _), ← pow_mul]

end OtsType

end LMS
