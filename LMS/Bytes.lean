module

public import LMS.Hash
public import Assay.Kat.Bytes

/-!
# Byte-string lemmas

Sizes of the hashes and encodings, reading `u32str` back, and slicing a concatenation of
equal-length byte arrays back into its parts: what the correctness proofs need to read a
signature back. The facts about `ByteArray` alone (reading a byte inside or after a prefix,
suffixes) are Assay's `Assay.Kat.Bytes`.
-/

@[expose] public section

namespace LMS

open Assay.Kat.Bytes

/-- The concatenation of no arrays is empty. -/
@[simp] theorem concatBytes_nil : concatBytes [] = ByteArray.empty := rfl

/-- Concatenation peels off its first array. -/
@[simp] theorem concatBytes_cons (x : ByteArray) (xs : List ByteArray) :
    concatBytes (x :: xs) = x ++ concatBytes xs := by
  simp only [concatBytes, List.foldl_cons, ByteArray.empty_append]
  exact foldl_append_eq x xs

/-- Concatenation of a joined list joins the concatenations. -/
@[simp] theorem concatBytes_append (xs ys : List ByteArray) :
    concatBytes (xs ++ ys) = concatBytes xs ++ concatBytes ys := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, ByteArray.append_assoc]

/-- The size of a concatenation is the sum of the sizes. -/
@[simp] theorem size_concatBytes (xs : List ByteArray) :
    (concatBytes xs).size = (xs.map ByteArray.size).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, ByteArray.size_append]

/-- The size of a concatenation of `n`-byte arrays is `n` times their count. -/
theorem size_concatBytes_of_uniform (n : Nat) (xs : List ByteArray)
    (h : ∀ x ∈ xs, x.size = n) : (concatBytes xs).size = n * xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [concatBytes_cons, ByteArray.size_append, List.length_cons]
    rw [h x (by simp), ih (fun y hy => h y (by simp [hy]))]
    simp [Nat.mul_succ, Nat.add_comm]

/-- Slicing the `i`-th block of `n` bytes out of a concatenation of `n`-byte arrays. -/
theorem extract_concatBytes_of_uniform (n : Nat) (xs : List ByteArray)
    (h : ∀ x ∈ xs, x.size = n) (i : Nat) (hi : i < xs.length) :
    (concatBytes xs).extract (n * i) (n * (i + 1)) = xs[i] := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    have hx : x.size = n := h x (by simp)
    cases i with
    | zero =>
      simp only [concatBytes_cons, Nat.mul_zero, Nat.zero_add, Nat.mul_one, List.getElem_cons_zero]
      rw [← hx]
      exact ByteArray.extract_append_eq_left rfl
    | succ i =>
      simp only [concatBytes_cons, List.getElem_cons_succ]
      have := ByteArray.extract_append_size_add (a := x) (b := concatBytes xs)
        (i := n * i) (j := n * (i + 1))
      rw [hx] at this
      rw [show n * (i + 1) = n + n * i by rw [Nat.mul_succ, Nat.add_comm],
        show n * (i + 1 + 1) = n + n * (i + 1) by rw [Nat.mul_succ, Nat.add_comm], this]
      exact ih (fun y hy => h y (by simp [hy])) i (by simpa using hi)

/-- `u32str` has four bytes. -/
@[simp] theorem size_u32str (x : Nat) : (u32str x).size = 4 := rfl

/-- `u16str` has two bytes. -/
@[simp] theorem size_u16str (x : Nat) : (u16str x).size = 2 := rfl

/-- `u8str` has one byte. -/
@[simp] theorem size_u8str (x : Nat) : (u8str x).size = 1 := rfl

/-- A digest has the hash function's output length. -/
@[simp] theorem size_digest (h : HashFn) (x : ByteArray) : (h.digest x).size = h.outBytes := by
  cases h <;> simp [HashFn.digest, HashFn.outBytes, ByteArray.size_extract]

/-- `readU32` reads back `u32str`. -/
theorem readU32_u32str_append (x : Nat) (hx : x < 2 ^ 32) (b : ByteArray) :
    readU32 (u32str x ++ b) 0 = some x := by
  have h4 : 4 ≤ (u32str x ++ b).size := by simp [ByteArray.size_append]
  have hget : ∀ i (hi : i < 4), (u32str x ++ b).get! i = (u32str x)[i]'(by simpa using hi) := by
    intro i hi
    change (u32str x ++ b).data[i]! = _
    rw [getElem!_pos (u32str x ++ b).data i (by simp; omega)]
    simp only [ByteArray.getElem_eq_getElem_data, ByteArray.data_append]
    exact Array.getElem_append_left (by simpa using hi)
  simp only [readU32, Nat.zero_add, h4, ite_true, hget 0 (by decide), hget 1 (by decide),
    hget 2 (by decide), hget 3 (by decide)]
  simp [u32str, ByteArray.getElem_eq_getElem_data, Nat.toUInt8]
  omega

/-- Reading inside a prefix `a` ignores what follows it. -/
theorem readU32_append_left (a b : ByteArray) (off : Nat) (h : off + 4 ≤ a.size) :
    readU32 (a ++ b) off = readU32 a off := by
  have h' : off + 4 ≤ (a ++ b).size := by simp [ByteArray.size_append]; omega
  simp only [readU32, h, h', ↓reduceIte, get!_append_left a b off (by omega),
    get!_append_left a b (off + 1) (by omega), get!_append_left a b (off + 2) (by omega),
    get!_append_left a b (off + 3) (by omega)]

/-- Reading after a prefix `a` reads the rest. -/
theorem readU32_append_size_add (a b : ByteArray) (off : Nat) :
    readU32 (a ++ b) (a.size + off) = readU32 b off := by
  simp only [readU32, ByteArray.size_append, Nat.add_assoc, get!_append_size_add]
  by_cases h : off + 4 ≤ b.size
  · have h' : a.size + (off + 4) ≤ a.size + b.size := by omega
    simp only [h, h', ↓reduceIte]
  · have h' : ¬ a.size + (off + 4) ≤ a.size + b.size := by omega
    simp only [h, h', ↓reduceIte]

/-- Reading right after a prefix `a` reads the rest from its start. -/
theorem readU32_append_size (a b : ByteArray) : readU32 (a ++ b) a.size = readU32 b 0 := by
  simpa using readU32_append_size_add a b 0

theorem get!_eq_getElem (b : ByteArray) (k : Nat) (h : k < b.size) : b.get! k = b[k] := by
  obtain ⟨arr⟩ := b
  simp only [ByteArray.get!, ByteArray.getElem_eq_getElem_data]
  exact getElem!_pos arr k h

/-- The four bytes that `readU32` reads are `u32str` of the value it returns. -/
theorem extract_of_readU32 (b : ByteArray) (off v : Nat) (h : readU32 b off = some v) :
    b.extract off (off + 4) = u32str v := by
  unfold readU32 at h
  split_ifs at h with hsz
  obtain rfl := Option.some.inj h.symm
  have hlt : ∀ i, (b.get! i).toNat < 256 := fun i => (b.get! i).toNat_lt
  have h0 := hlt off; have h1 := hlt (off + 1); have h2 := hlt (off + 2); have h3 := hlt (off + 3)
  rw [get!_eq_getElem b off (by omega)] at h0 ⊢
  rw [get!_eq_getElem b (off + 1) (by omega)] at h1 ⊢
  rw [get!_eq_getElem b (off + 2) (by omega)] at h2 ⊢
  rw [get!_eq_getElem b (off + 3) (by omega)] at h3 ⊢
  apply ByteArray.ext_getElem
  · rw [size_u32str, ByteArray.size_extract]; omega
  intro i hi hi'
  rw [ByteArray.getElem_extract]
  have hi4 : i < 4 := by rw [size_u32str] at hi'; exact hi'
  simp only [ByteArray.getElem_eq_getElem_data] at h0 h1 h2 h3 ⊢
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;> simp only [u32str] <;>
    apply UInt8.toNat_inj.1 <;> simp [Nat.toUInt8] <;> omega

/-- A slice of `len` blocks of `n` bytes is the concatenation of its blocks. -/
theorem extract_eq_concatBytes_ofFn (b : ByteArray) (a n : Nat) :
    ∀ len, b.extract a (a + n * len) =
      concatBytes (List.ofFn fun i : Fin len => b.extract (a + n * i) (a + n * (i + 1)))
  | 0 => by simp
  | len + 1 => by
    rw [List.ofFn_succ_last, concatBytes_append]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [← extract_eq_concatBytes_ofFn b a n len,
      ByteArray.extract_eq_extract_append_extract (a + n * len) (by omega)
        (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.le_succ _)) _)]
    simp

end LMS
