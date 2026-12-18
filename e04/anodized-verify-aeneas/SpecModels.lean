import AnodizedModel
import Arithmetic.Scalar.Model

open Aeneas Std Result
open e04

/-! Interpret the executable Rust spec helpers. The loop invariants
follow e03's `pow2_spec` and byte-value proofs. Backend correctness is proved
separately by the proofs adapted from the reference fork.
-/

@[step] theorem pow2_spec (k : Std.U32) :
    model.pow2 k ⦃ z => z.toInt = (2 : Int) ^ k.val ⦄ := by
  unfold model.pow2
  step
  unfold model.pow2_loop
  apply Std.loop.spec_decr_nat
    (measure := fun p => p.1.«end».val - p.1.start.val)
    (inv := fun p => p.1.start.val ≤ k.val ∧ p.1.«end» = k ∧
      p.2.toInt = (2 : Int) ^ p.1.start.val)
  · rintro ⟨it, p⟩ ⟨hle, hend, hp⟩
    unfold model.pow2_loop.body
    by_cases hlt : it.start.val < it.«end».val
    · step with (Std.core.iter.range.IteratorRange.next_U32_some_spec it hlt)
      step*
    · step with (Std.core.iter.range.IteratorRange.next_U32_none_spec it (by omega))
      step*
  · simp_all

@[step] theorem p_spec :
    field.p ⦃ z => z.toInt = (curve25519.p : Int) ∧ z.toInt ≠ 0 ⦄ := by
  unfold field.p
  step*
  norm_num [curve25519.p_eq_numeral, *]

def limbValue {ty : UScalarTy} (xs : List (UScalar ty)) (bits count : Nat) : Nat :=
  ∑ j ∈ Finset.range count, 2 ^ (bits * j) * xs[j]!.val

private theorem limbValue_succ {ty : UScalarTy} (xs : List (UScalar ty)) (bits i : Nat)
    (hi : i < xs.length) :
    limbValue xs bits (i + 1) = limbValue xs bits i + 2 ^ (bits * i) * xs[i].val := by
  simp [limbValue, Finset.sum_range_succ, List.getElem?_eq_getElem hi]

-- The three digit loops maintain the same weighted prefix sum and next weight.
local macro "sum_digits " xs:term:max " width " bits:term:max " using " body:ident : tactic =>
  `(tactic|(
    apply Std.loop.spec_decr_nat
      (measure := fun p => ($xs).length - p.1.start.val)
      (inv := fun p => p.1.start.val ≤ ($xs).length ∧
        p.1.«end».val = ($xs).length ∧
        p.2.1.toInt = (limbValue $xs $bits p.1.start.val : Int) ∧
        p.2.2.toInt = (2 : Int) ^ ($bits * p.1.start.val))
    · rintro ⟨it, acc, weight⟩ ⟨hle, hend, hacc, hweight⟩
      dsimp only at hle hend hacc hweight
      unfold $body
      by_cases hlt : it.start.val < it.«end».val
      · step with (Std.core.iter.range.IteratorRange.next_Usize_some_spec it hlt) as ⟨opt, _, hopt, _, _⟩
        subst opt
        step*
        simp_lists
        all_goals
          have hi : it.start.val < ($xs).length := hend ▸ hlt
          simp_all [limbValue_succ, Nat.mul_add, pow_add] <;> omega
      · step with (Std.core.iter.range.IteratorRange.next_Usize_none_spec it (by omega))
        step*
    · simp_all [limbValue]))

@[step] theorem limbs_spec (xs : Aeneas.Std.Slice Std.U64) (bits : Std.U32) :
    model.limbs xs bits ⦃ z => z.toInt = limbValue xs.val bits.val xs.val.length ⦄ := by
  unfold model.limbs
  step*
  unfold model.limbs_loop
  sum_digits xs.val width bits.val using model.limbs_loop.body

@[step] theorem bytes_spec (xs : Aeneas.Std.Slice Std.U8) :
    model.bytes xs ⦃ z => z.toInt = limbValue xs.val 8 xs.val.length ⦄ := by
  unfold model.bytes
  step*
  unfold model.bytes_loop
  sum_digits xs.val width 8 using model.bytes_loop.body

@[step] theorem wide_spec (xs : Std.Array Std.U128 9#usize) :
    model.wide xs ⦃ z => z.toInt = limbValue xs.val 52 9 ⦄ := by
  unfold model.wide
  step*
  unfold model.wide_loop
  sum_digits xs.val width 52 using model.wide_loop.body

-- At each iteration the bound has been checked for every earlier limb.
local macro "check_bounds " xs:term:max " width " bits:term:max " using " body:ident : tactic =>
  `(tactic|(
    apply Std.loop.spec_decr_nat
      (measure := fun it => ($xs).length - it.start.val)
      (inv := fun it => it.start.val ≤ ($xs).length ∧ it.«end».val = ($xs).length ∧
        ∀ i < it.start.val, ($xs)[i]!.val < 2 ^ $bits)
    · intro it ⟨hle, hend, hchecked⟩
      unfold $body
      by_cases hlt : it.start.val < it.«end».val
      · step with (Std.core.iter.range.IteratorRange.next_Usize_some_spec it hlt) as ⟨opt, _, hopt, _, _⟩
        subst opt
        step*
        all_goals
          have hi : it.start.val < ($xs).length := hend ▸ hlt
          simp_all [getElem!_pos]
          norm_cast at *
          grind
      · step with (Std.core.iter.range.IteratorRange.next_Usize_none_spec it (by omega))
        step*
    · simp))

@[step] theorem bounded_spec (a : Std.Array Std.U64 5#usize) (bits : Std.U32) :
    model.bounded a bits ⦃ b => b = decide (∀ i < 5, a.val[i]!.val < 2 ^ bits.val) ⦄ := by
  unfold model.bounded
  step
  unfold model.bounded_loop
  check_bounds a.val width bits.val using model.bounded_loop.body

@[step] theorem wide_bounded_spec (a : Std.Array Std.U128 9#usize) (bits : Std.U32) :
    model.wide_bounded a bits ⦃ b => b = decide (∀ i < 9, a.val[i]!.val < 2 ^ bits.val) ⦄ := by
  unfold model.wide_bounded
  step
  unfold model.wide_bounded_loop
  check_bounds a.val width bits.val using model.wide_bounded_loop.body

@[step] theorem l_spec : constants.l ⦃ z => z.toInt = (curve25519.L : Int) ⦄ := by
  unfold constants.l
  step*
  norm_num [curve25519.L_eq_numeral, *]

set_option exponentiation.threshold 260 in
@[step] theorem radix_spec :
    model.radix ⦃ z => z.toInt = (scalar.montgomeryRadix : Int) ∧ z.toInt ≠ 0 ⦄ := by
  unfold model.radix
  step*
  simp [scalar.montgomeryRadix_def, *]

@[step] theorem array_u64_eq_self {n : Usize} (a : Std.Array U64 n) :
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU64 a a ⦃ b => b = true ⦄ := by
  unfold core.array.equality.PartialEqArray.eq
  simp only [ite_true]
  generalize a.val = xs
  induction xs with
  | nil => simp [pure]
  | cons x xs ih =>
    simpa [List.zip, List.zipWith, List.allM, core.cmp.PartialEqU64,
      core.cmp.impls.PartialEqU64.ne] using ih

@[step] theorem limb_sum_spec (r a b : field.FieldElement51)
    (h : ∀ i < 5, r[i]!.val = a[i]!.val + b[i]!.val) :
    field_model.limb_sum r a b ⦃ result => result = true ⦄ := by
  unfold field_model.limb_sum field_model.limb_sum_loop
  apply Std.loop.spec_decr_nat (measure := fun s => 5 - s.1.start.val)
    (inv := fun s => s.1.start.val ≤ 5 ∧ s.1.«end».val = 5 ∧
      s.2.1 = r ∧ s.2.2.1 = a ∧ s.2.2.2 = b)
  · rintro ⟨it, _, _, _⟩ ⟨hle, hend, rfl, rfl, rfl⟩
    dsimp only at hle hend
    unfold field_model.limb_sum_loop.body
    by_cases hlt : it.start.val < it.«end».val
    · step with (Std.core.iter.range.IteratorRange.next_Usize_some_spec it hlt)
      have hs := h it.start.val (by omega)
      simp (disch := scalar_tac) only [Array.getElem!_Nat_eq, getElem!_pos] at hs
      step*
    · step with (Std.core.iter.range.IteratorRange.next_Usize_none_spec it (by omega))
      step*
  · simp

@[step] theorem updated_limb_spec (a : scalar.Scalar52) (index : Usize) (new : U64) :
    scalar_model.updated_limb (a.set index new) a index new ⦃ b => b = true ⦄ := by
  unfold scalar_model.updated_limb scalar_model.updated_limb_loop
  apply Std.loop.spec_decr_nat (measure := fun s => 5 - s.1.start.val)
    (inv := fun s => s.1.start.val ≤ 5 ∧ s.1.«end».val = 5 ∧
      s.2.1 = a.set index new ∧ s.2.2 = a)
  · rintro ⟨it, r, a1⟩ ⟨hle, hend, hr, ha⟩
    dsimp only at hle hend hr ha
    subst r a1
    unfold scalar_model.updated_limb_loop.body
    by_cases hlt : it.start.val < it.«end».val
    · step with (Std.core.iter.range.IteratorRange.next_Usize_some_spec it hlt)
      step*
      all_goals simp_all
      all_goals split <;> step*
      all_goals simp_all [List.getElem_set]
      all_goals grind
    · step with (Std.core.iter.range.IteratorRange.next_Usize_none_spec it (by omega))
      step*
  · simp

/-- The Rust model maintains the residue after each squaring. -/
@[step] theorem repeated_square_spec (x : anodized_logic.arithmetic.int) (k : U32)
    (hx : 0 ≤ x.toInt) :
    model.repeated_square x k ⦃ z => z.toInt = x.toInt ^ 2 ^ k.val % (curve25519.p : Int) ⦄ := by
  unfold model.repeated_square
  step as ⟨m, hm, _⟩
  step as ⟨r, hr⟩
  unfold model.repeated_square_loop
  apply Std.loop.spec_decr_nat (measure := fun s => k.val - s.1.start.val)
    (inv := fun s => s.1.start.val ≤ k.val ∧ s.1.«end» = k ∧
      s.2.toInt = x.toInt ^ 2 ^ s.1.start.val % (curve25519.p : Int))
  · rintro ⟨it, acc⟩ ⟨hle, hend, hacc⟩
    dsimp only at hle hend hacc
    unfold model.repeated_square_loop.body
    by_cases hlt : it.start.val < it.«end».val
    · step with (Std.core.iter.range.IteratorRange.next_U32_some_spec it hlt)
      step*
      simp_all only [Int.tmod_eq_emod_of_nonneg (mul_self_nonneg _)]
      refine ⟨by omega, trivial, ?_, by omega⟩
      rw [← Int.mul_emod, Nat.pow_succ 2 it.start.val, pow_mul, sq]
    · step with (Std.core.iter.range.IteratorRange.next_U32_none_spec it (by omega))
      step*
  · simp [hr, hm, Int.tmod_eq_emod_of_nonneg hx]
