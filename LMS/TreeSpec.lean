/-
Copyright (c) 2026 swva-technologies. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import LMS.Tree
public import LMS.Bytes
public import Mathlib.Data.Nat.Bitwise

/-!
# The Merkle tree

The LMS tree as a recursive specification, `LmsType.node`: node `j` of level `lv` (leaves at
level 0) hashes nodes `2j` and `2j + 1` of level `lv - 1` under its node number
`2^(h - lv) + j` (RFC 8554 Algorithm 5). The executable tree `LmsType.tree` holds these nodes
(`tree_getElem`), and climbing from a leaf along its authentication path reaches the root
(`climb_node`).
-/

@[expose] public section

namespace LMS

namespace LmsType

/-- Node `j` of level `lv` of the tree over the leaf hashes `leaf`. -/
def node (lt : LmsType) (ident : ByteArray) (leaf : Nat → ByteArray) : Nat → Nat → ByteArray
  | 0, j => leaf j
  | lv + 1, j => lt.interiorHash ident (2 ^ (lt.h - lv - 1) + j) (lt.node ident leaf lv (2 * j))
      (lt.node ident leaf lv (2 * j + 1))

variable (t : LmsType)

/-- The levels from `cur` upwards, `i` steps: `levelUp` applied `i` times. -/
def upN (lt : LmsType) (ident : ByteArray) (lv : Nat) (cur : Array ByteArray) :
    Nat → Array ByteArray
  | 0 => cur
  | i + 1 => lt.levelUp ident (lv + i) (lt.upN ident lv cur i)

/-- Level `i` of the levels built from `cur` is `levelUp` applied `i` times. -/
theorem getElem_levelsFrom (ident : ByteArray) (k : Nat) :
    ∀ (lv : Nat) (cur : Array ByteArray) (i : Nat), i ≤ k →
      (t.levelsFrom ident lv cur k)[i]! = t.upN ident lv cur i := by
  induction k with
  | zero =>
    intro lv cur i hi
    obtain rfl : i = 0 := by omega
    rfl
  | succ k ih =>
    intro lv cur i hi
    cases i with
    | zero => rfl
    | succ i =>
      simp only [levelsFrom, List.getElem!_cons_succ]
      rw [ih (lv + 1) _ i (by omega)]
      clear ih hi
      induction i with
      | zero => simp [upN]
      | succ i ih =>
        simp only [upN] at ih ⊢
        rw [ih]
        congr 1
        omega

/-- The level above `cur` has half its nodes. -/
theorem size_levelUp (ident : ByteArray) (lv : Nat) (cur : Array ByteArray) :
    (t.levelUp ident lv cur).size = cur.size / 2 := by
  simp [levelUp]

/-- Node `j` of the level above `cur` hashes nodes `2j` and `2j + 1` of `cur`. -/
theorem getElem_levelUp (ident : ByteArray) (lv : Nat) (cur : Array ByteArray) (j : Nat)
    (hj : j < cur.size / 2) :
    (t.levelUp ident lv cur)[j]! = t.interiorHash ident (2 ^ (t.h - lv - 1) + j)
      cur[2 * j]! cur[2 * j + 1]! := by
  rw [getElem!_pos _ _ (by simp [size_levelUp, hj])]
  simp [levelUp]

/-- The leaf hash of leaf `q`. -/
def leafOf (ots : OtsType) (ident seed : ByteArray) (q : Nat) : ByteArray :=
  t.leafHash ident (2 ^ t.h + q) (ots.publicK ident q (ots.privateKey ident seed q))

/-- Level `i` of the executable tree has `2^(h - i)` nodes, the specification's. -/
theorem upN_leaves (ots : OtsType) (ident seed : ByteArray) (i : Nat) (hi : i ≤ t.h) :
    (t.upN ident 0 (t.leaves ots ident seed) i).size = 2 ^ (t.h - i) ∧
      ∀ j < 2 ^ (t.h - i), (t.upN ident 0 (t.leaves ots ident seed) i)[j]! =
        t.node ident (t.leafOf ots ident seed) i j := by
  induction i with
  | zero =>
    refine ⟨by simp [upN, leaves], fun j hj => ?_⟩
    rw [getElem!_pos _ _ (by simpa [upN, leaves] using hj)]
    simp [upN, leaves, node, leafOf]
  | succ i ih =>
    obtain ⟨hsize, hget⟩ := ih (by omega)
    have hpow : 2 ^ (t.h - i) / 2 = 2 ^ (t.h - (i + 1)) := by
      rw [show t.h - i = t.h - (i + 1) + 1 by omega, Nat.pow_succ, Nat.mul_div_cancel _ (by decide)]
    refine ⟨by simp [upN, size_levelUp, hsize, hpow], fun j hj => ?_⟩
    simp only [upN, Nat.zero_add]
    rw [getElem_levelUp _ _ _ _ _ (by rw [hsize, hpow]; exact hj)]
    have h2 : 2 * j + 1 < 2 ^ (t.h - i) := by
      rw [show t.h - i = t.h - (i + 1) + 1 by omega, Nat.pow_succ]; omega
    rw [hget _ (by omega), hget _ h2]
    simp only [node]

/-- Node `j` of level `lv ≤ h` of the executable tree is the specification's node. -/
theorem tree_getElem (ots : OtsType) (ident seed : ByteArray) (lv j : Nat) (hlv : lv ≤ t.h)
    (hj : j < 2 ^ (t.h - lv)) :
    (t.tree ots ident seed)[lv]![j]! = t.node ident (t.leafOf ots ident seed) lv j := by
  rw [tree, getElem_levelsFrom _ _ _ _ _ _ hlv]
  exact (t.upN_leaves ots ident seed lv hlv).2 j hj

/-- Climbing from node `j` of level `lv`, numbered `2^m + j` with `m = h - lv`, along its
siblings reaches the root. -/
theorem climb_node (ident : ByteArray) (leaf : Nat → ByteArray) (m : Nat) :
    ∀ lv j, lv + m = t.h → j < 2 ^ m →
      t.climb ident (2 ^ m + j) (t.node ident leaf lv j)
        ((List.range m).map fun i => t.node ident leaf (lv + i) ((j / 2 ^ i) ^^^ 1)) =
      t.node ident leaf t.h 0 := by
  induction m with
  | zero =>
    intro lv j hlv hj
    obtain rfl : j = 0 := by omega
    obtain rfl : lv = t.h := by omega
    simp [climb]
  | succ m ih =>
    intro lv j hlv hj
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    simp only [climb, Nat.add_zero, Nat.pow_zero, Nat.div_one]
    have hparent : (2 ^ (m + 1) + j) / 2 = 2 ^ m + j / 2 := by rw [Nat.pow_succ]; omega
    have hnum : 2 ^ (t.h - lv - 1) + j / 2 = 2 ^ m + j / 2 := by
      rw [show t.h - lv - 1 = m by omega]
    have hup : t.node ident leaf (lv + 1) (j / 2) =
        (if (2 ^ (m + 1) + j) % 2 = 1 then
          t.interiorHash ident ((2 ^ (m + 1) + j) / 2) (t.node ident leaf lv (j ^^^ 1))
            (t.node ident leaf lv j)
        else t.interiorHash ident ((2 ^ (m + 1) + j) / 2) (t.node ident leaf lv j)
          (t.node ident leaf lv (j ^^^ 1))) := by
      simp only [node, hnum, hparent]
      rcases Nat.even_or_odd j with he | ho
      · have h0 : (2 ^ (m + 1) + j) % 2 = 0 := by
          rw [Nat.pow_succ]; obtain ⟨k, rfl⟩ := he; omega
        simp only [h0, Nat.zero_ne_one, ↓reduceIte, Nat.xor_one_of_even he]
        obtain ⟨k, rfl⟩ := he
        congr 2 <;> omega
      · have h1 : (2 ^ (m + 1) + j) % 2 = 1 := by
          rw [Nat.pow_succ]; obtain ⟨k, rfl⟩ := ho; omega
        simp only [h1, ↓reduceIte, Nat.xor_one_of_odd ho]
        obtain ⟨k, rfl⟩ := ho
        congr 2 <;> omega
    rw [← hup]
    have hrest : ((List.range m).map fun i =>
        t.node ident leaf (lv + (i + 1)) ((j / 2 ^ (i + 1)) ^^^ 1)) =
        (List.range m).map fun i => t.node ident leaf (lv + 1 + i) ((j / 2 / 2 ^ i) ^^^ 1) := by
      apply List.map_congr_left
      intro i _
      rw [Nat.pow_succ', ← Nat.div_div_eq_div_mul, show lv + (i + 1) = lv + 1 + i by omega]
    simp only [Function.comp_def]
    rw [hrest, hparent]
    exact ih (lv + 1) (j / 2) (by omega) (by rw [Nat.pow_succ] at hj; omega)

end LmsType

end LMS
