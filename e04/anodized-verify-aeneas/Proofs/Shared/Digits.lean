module
public import translation.Funs
public import Mathlib.Data.Nat.Digits.Lemmas
public import Mathlib.Tactic.LinearCombination
public import Aeneas.Std.Scalar.Notations
import Aeneas.Tactic.Step.Step
public section

/-! Arithmetic representations adapted from the reference fork's
`ForHumans/Specs/Representation/Array` module.
See e04/LICENSE for the upstream BSD-3-Clause license.
-/

open Aeneas Aeneas.Std

@[expose] def Aeneas.Std.Array.asNat {ty : UScalarTy} {n : Usize} (bits : ℕ) (a : Array (UScalar ty) n) : ℕ :=
  Nat.ofDigits (2 ^ bits) (a.val.map (·.val))

theorem Aeneas.Std.Array.asNat_def {ty : UScalarTy} {n : Usize}
    (bits : Nat) (a : Array (UScalar ty) n) :
    a.asNat bits = Nat.ofDigits (2 ^ bits) (a.val.map (·.val)) := rfl

/-! # Lemmas about `Array.asNat`

The value of an array as little-endian digits in radix `2 ^ bits`: as a sum (`asNat_eq_sum`),
unfolded for five and nine digits, its bounds, its digits, its injectivity, and how it changes
when a digit is set. -/

/-! ## Digits of natural numbers -/

namespace Nat

/-- A little-endian number with `k` digits below `2 ^ bits` is below `2 ^ (bits * k)`. -/
theorem sum_pow_mul_lt (bits k : ℕ) (x : ℕ → ℕ) (hx : ∀ j < k, x j < 2 ^ bits) :
    ∑ j ∈ Finset.range k, 2 ^ (bits * j) * x j < 2 ^ (bits * k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Nat.mul_succ, Nat.pow_add]
    calc ∑ j ∈ Finset.range k, 2 ^ (bits * j) * x j + 2 ^ (bits * k) * x k
        < 2 ^ (bits * k) + 2 ^ (bits * k) * x k :=
          Nat.add_lt_add_right (ih fun j hj => hx j (by omega)) _
      _ = 2 ^ (bits * k) * (x k + 1) := by ring
      _ ≤ 2 ^ (bits * k) * 2 ^ bits := Nat.mul_le_mul_left _ (hx k (by omega))

/-- Digit `j` of a number written with digits below `b`. -/
theorem ofDigits_div_pow_mod (b : ℕ) (L : List ℕ) (hL : ∀ d ∈ L, d < b) (j : ℕ) :
    Nat.ofDigits b L / b ^ j % b = L[j]! := by
  induction L generalizing j with
  | nil => simp
  | cons d L ih =>
    have hd : d < b := hL d List.mem_cons_self
    have hb : 0 < b := by omega
    rw [Nat.ofDigits_cons]
    cases j with
    | zero => simp [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hd]
    | succ j =>
      rw [Nat.pow_succ', ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ hb,
        Nat.div_eq_of_lt hd, Nat.zero_add, ih (fun d' hd' => hL d' (List.mem_cons_of_mem _ hd'))]
      simp

/-- The first `k` digits of `x` in radix `b` give `x % b ^ k`. -/
theorem sum_digits_eq_mod (b k x : ℕ) :
    ∑ j ∈ Finset.range k, b ^ j * (x / b ^ j % b) = x % b ^ k := by
  induction k with
  | zero => simp [Nat.mod_one]
  | succ k ih => rw [Finset.sum_range_succ, ih, Nat.mod_pow_succ]

end Nat

namespace Aeneas.Std.Array

/-! ## The value as a sum -/

/-- `asNat` as a weighted sum of the digits. -/
theorem asNat_eq_sum {ty : UScalarTy} {n : Usize} (bits : ℕ) (a : Array (UScalar ty) n) :
    a.asNat bits = ∑ i ∈ Finset.range n.val, 2 ^ (bits * i) * a[i]!.val := by
  have h : a.val.length = n.val := by simp
  simp only [Array.asNat_def, Array.getElem!_Nat_eq]
  rw [← h]
  generalize a.val = l
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.length_cons, Finset.sum_range_succ']
    simp [Nat.ofDigits, ih, pow_succ, pow_mul, Finset.mul_sum]
    ring_nf

/-- `asNat` of five digits, unfolded. -/
theorem asNat_five {ty : UScalarTy} (bits : ℕ) (a : Array (UScalar ty) 5#usize) :
    a.asNat bits = a[0]!.val + 2 ^ bits * a[1]!.val + 2 ^ (2 * bits) * a[2]!.val
      + 2 ^ (3 * bits) * a[3]!.val + 2 ^ (4 * bits) * a[4]!.val := by
  have h : a.val.length = 5 := by simp
  simp only [Array.asNat_def, Array.getElem!_Nat_eq]
  generalize a.val = l at h ⊢
  match l, h with
  | [x0, x1, x2, x3, x4], _ =>
    simp only [Nat.ofDigits, List.map_cons, List.map_nil, Nat.cast_id, List.getElem!_cons_zero,
      List.getElem!_cons_succ]
    ring

/-- `asNat` of nine digits, unfolded. -/
theorem asNat_nine {ty : UScalarTy} (bits : ℕ) (a : Array (UScalar ty) 9#usize) :
    a.asNat bits = a[0]!.val + 2 ^ bits * a[1]!.val + 2 ^ (2 * bits) * a[2]!.val
      + 2 ^ (3 * bits) * a[3]!.val + 2 ^ (4 * bits) * a[4]!.val + 2 ^ (5 * bits) * a[5]!.val
      + 2 ^ (6 * bits) * a[6]!.val + 2 ^ (7 * bits) * a[7]!.val
      + 2 ^ (8 * bits) * a[8]!.val := by
  have h : a.val.length = 9 := by simp
  simp only [Array.asNat_def, Array.getElem!_Nat_eq]
  generalize a.val = l at h ⊢
  match l, h with
  | [x0, x1, x2, x3, x4, x5, x6, x7, x8], _ =>
    simp only [Nat.ofDigits, List.map_cons, List.map_nil, Nat.cast_id, List.getElem!_cons_zero,
      List.getElem!_cons_succ]
    ring

/-- Grouping the digits of an array into `m` blocks of `w` digits. -/
theorem asNat_eq_sum_blocks {ty : UScalarTy} {n : Usize} (bits w m : ℕ) (a : Array (UScalar ty) n)
    (h : w * m = n.val) :
    a.asNat bits = ∑ k ∈ Finset.range m,
      2 ^ (bits * w * k) * ∑ j ∈ Finset.range w, 2 ^ (bits * j) * a[w * k + j]!.val := by
  rw [asNat_eq_sum, ← h]
  clear h
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih, Finset.sum_range_succ, Finset.mul_sum]
    refine congrArg (_ + ·) (Finset.sum_congr rfl fun j _ => ?_)
    rw [← Nat.mul_assoc, ← Nat.pow_add]
    ring_nf

/-! ## Bounds and digits -/

/-- An array with digits below `2 ^ bits` represents a number below `2 ^ (bits * n)`. -/
theorem asNat_lt {ty : UScalarTy} {n : Usize} (bits : ℕ) (a : Array (UScalar ty) n)
    (h : ∀ i < n.val, a[i]!.val < 2 ^ bits) :
    a.asNat bits < 2 ^ (bits * n.val) := by
  rw [asNat_eq_sum]
  exact Nat.sum_pow_mul_lt bits n.val (fun j => a[j]!.val) h

/-- Digit `j` of an array whose digits are below `2 ^ bits`. -/
theorem asNat_div_pow_mod {ty : UScalarTy} {n : Usize} (bits : ℕ) (a : Array (UScalar ty) n)
    (ha : ∀ i < n.val, a[i]!.val < 2 ^ bits) (j : ℕ) :
    a.asNat bits / 2 ^ (bits * j) % 2 ^ bits = a[j]!.val := by
  have hL : ∀ d ∈ a.val.map (·.val), d < 2 ^ bits := by
    intro d hd
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hd
    simp only [List.length_map, List.getElem_map] at hi ⊢
    have := ha i (by simpa using hi)
    rwa [Array.getElem!_Nat_eq, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hi,
      Option.getD_some] at this
  rw [Array.asNat_def, pow_mul, Nat.ofDigits_div_pow_mod _ _ hL j, Array.getElem!_Nat_eq]
  simp only [List.getElem!_eq_getElem?_getD, List.getElem?_map]
  by_cases hj : j < a.val.length
  · rw [List.getElem?_eq_getElem hj]
    rfl
  · rw [List.getElem?_eq_none (Nat.not_lt.mp hj), Option.map_none, Option.getD_none,
      Option.getD_none, UScalar.default_val]
    rfl

/-- An array of `n`-bit scalars is determined by its value in radix `2 ^ n`. -/
theorem eq_of_asNat_eq {ty : UScalarTy} {n : Usize} {a b : Array (UScalar ty) n}
    (h : a.asNat ty.numBits = b.asNat ty.numBits) : a = b := by
  have hlt : ∀ (l : List (UScalar ty)), ∀ x ∈ l.map (·.val), x < 2 ^ ty.numBits := by
    intro l x hx
    obtain ⟨y, -, rfl⟩ := List.mem_map.mp hx
    exact y.hBounds
  have hbits : ty.numBits ≠ 0 := by
    rcases System.Platform.numBits_eq with hnb | hnb <;> cases ty <;> simp [hnb]
  have hmap := Nat.ofDigits_inj_of_len_eq (Nat.one_lt_two_pow hbits)
    (by simp) (hlt a.val) (hlt b.val) (by rwa [asNat_def, asNat_def] at h)
  exact Array.ext a b
    (List.map_injective_iff.mpr (fun x y hxy => UScalar.eq_of_val_eq hxy) hmap)

/-- `asNat` is additive limb by limb, with a sum on both sides. -/
theorem asNat_add_eq_add {ty : UScalarTy} {n : Usize} (bits : ℕ) (a b c d : Array (UScalar ty) n)
    (h : ∀ i < n.val, a[i]!.val + b[i]!.val = c[i]!.val + d[i]!.val) :
    a.asNat bits + b.asNat bits = c.asNat bits + d.asNat bits := by
  simp only [asNat_eq_sum, ← Finset.sum_add_distrib, ← mul_add]
  exact Finset.sum_congr rfl fun i hi => by rw [h i (Finset.mem_range.mp hi)]

/-- `asNat` is additive limb by limb. -/
theorem asNat_add_eq {ty : UScalarTy} {n : Usize} (bits : ℕ) (a b c : Array (UScalar ty) n)
    (h : ∀ i < n.val, a[i]!.val + b[i]!.val = c[i]!.val) :
    a.asNat bits + b.asNat bits = c.asNat bits := by
  simp only [asNat_eq_sum, ← Finset.sum_add_distrib, ← mul_add]
  exact Finset.sum_congr rfl fun i hi => by rw [h i (Finset.mem_range.mp hi)]

/-! ## Setting a digit -/

/-- The digit sum of the first `k + 1` digits after setting digit `k` to `x`. -/
theorem sum_range_succ_set {ty : UScalarTy} {n : Usize} (bits : ℕ) (a : Array (UScalar ty) n)
    (k : Usize) (x : UScalar ty) (hk : k.val < n.val) :
    ∑ j ∈ Finset.range (k.val + 1), 2 ^ (bits * j) * (a.set k x)[j]!.val
      = ∑ j ∈ Finset.range k.val, 2 ^ (bits * j) * a[j]!.val + 2 ^ (bits * k.val) * x.val := by
  rw [Finset.sum_range_succ, Array.getElem!_Nat_set_eq _ _ _ _ ⟨rfl, by simpa using hk⟩]
  refine congrArg (· + _) (Finset.sum_congr rfl fun j hj => ?_)
  rw [Array.getElem!_Nat_set_ne _ _ _ _ (Nat.ne_of_gt (Finset.mem_range.mp hj))]

/-- Setting digit `k` changes the value by the difference of the digits, weighted by
`2 ^ (bits * k)`. -/
theorem asNat_set_add {ty : UScalarTy} {n : Usize} (bits : ℕ) (a : Array (UScalar ty) n)
    (k : Usize) (x : UScalar ty) (hk : k.val < n.val) :
    (a.set k x).asNat bits + 2 ^ (bits * k.val) * a[k.val]!.val
      = a.asNat bits + 2 ^ (bits * k.val) * x.val := by
  have hmem : k.val ∈ Finset.range n.val := Finset.mem_range.mpr hk
  rw [asNat_eq_sum, asNat_eq_sum, ← Finset.add_sum_erase _ _ hmem,
    ← Finset.add_sum_erase _ _ hmem,
    Array.getElem!_Nat_set_eq _ _ _ _ ⟨rfl, by simpa using hk⟩]
  have hrest : ∑ j ∈ (Finset.range n.val).erase k.val, 2 ^ (bits * j) * (a.set k x)[j]!.val
      = ∑ j ∈ (Finset.range n.val).erase k.val, 2 ^ (bits * j) * a[j]!.val :=
    Finset.sum_congr rfl fun j hj => by
      rw [Array.getElem!_Nat_set_ne _ _ _ _ (Ne.symm (Finset.ne_of_mem_erase hj))]
  rw [hrest]
  ring

end Aeneas.Std.Array
