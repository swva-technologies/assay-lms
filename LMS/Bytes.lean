module

public import LMS.Hash

/-!
# Byte-string lemmas

Sizes of the hashes and encodings, and slicing a concatenation of equal-length byte arrays
back into its parts: what the correctness proofs need to read a signature back.
-/

@[expose] public section

namespace LMS

/-- Folding `++` from an accumulator appends the fold from the empty array. -/
theorem foldl_append_eq (acc : ByteArray) (xs : List ByteArray) :
    xs.foldl (· ++ ·) acc = acc ++ xs.foldl (· ++ ·) ByteArray.empty := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rw [ih (acc ++ x), ih (ByteArray.empty ++ x), ByteArray.empty_append, ByteArray.append_assoc]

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

/-- Reading after a prefix `a` reads the rest, byte by byte. -/
theorem get!_append_size_add (a b : ByteArray) (k : Nat) :
    (a ++ b).get! (a.size + k) = b.get! k := by
  change (a ++ b).data[a.size + k]! = b.data[k]!
  by_cases hk : k < b.size
  · rw [getElem!_pos (a ++ b).data _ (by simp; omega), getElem!_pos b.data _ (by simpa using hk)]
    simp only [ByteArray.data_append]
    rw [Array.getElem_append_right (by simp)]
    simp
  · rw [getElem!_neg (a ++ b).data _ (by simp; omega), getElem!_neg b.data _ (by simpa using hk)]

/-- Reading inside a prefix `a` reads `a`, byte by byte. -/
theorem get!_append_left (a b : ByteArray) (k : Nat) (hk : k < a.size) :
    (a ++ b).get! k = a.get! k := by
  change (a ++ b).data[k]! = a.data[k]!
  rw [getElem!_pos (a ++ b).data _ (by simp; omega), getElem!_pos a.data _ (by simpa using hk)]
  simp only [ByteArray.data_append]
  exact Array.getElem_append_left _

/-- Reading inside a prefix `a` ignores what follows it. -/
theorem readU32_append_left (a b : ByteArray) (off : Nat) (h : off + 4 ≤ a.size) :
    readU32 (a ++ b) off = readU32 a off := by
  have h' : off + 4 ≤ (a ++ b).size := by simp [ByteArray.size_append]; omega
  simp only [readU32, h, h', ↓reduceIte, get!_append_left a b off (by omega),
    get!_append_left a b (off + 1) (by omega), get!_append_left a b (off + 2) (by omega),
    get!_append_left a b (off + 3) (by omega)]

/-- The suffix of `a ++ b` after `a` is `b`. -/
theorem extract_append_size_size (a b : ByteArray) : (a ++ b).extract a.size (a ++ b).size = b :=
  ByteArray.extract_append_eq_right rfl (by simp [ByteArray.size_append])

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

end LMS
