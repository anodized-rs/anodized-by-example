import IntExternal
import Arithmetic.Scalar.Model

open Aeneas Std Result
open e04

/-! Interpret the executable Rust specification helpers. The loop invariants
follow e03's `pow2_spec` and byte-value proofs. Backend correctness is proved
separately by the proofs adapted from the reference fork.
-/

@[step] theorem pow2_spec (k : Std.U32) :
    specs.pow2 k ⦃ z => z.toInt = (2 : Int) ^ k.val ⦄ := by
  unfold specs.pow2
  step
  unfold specs.pow2_loop
  apply Std.loop.spec_decr_nat
    (measure := fun p => p.1.«end».val - p.1.start.val)
    (inv := fun p => p.1.start.val ≤ k.val ∧ p.1.«end» = k ∧
      p.2.toInt = (2 : Int) ^ p.1.start.val)
  · rintro ⟨it, p⟩ ⟨hle, hend, hp⟩
    unfold specs.pow2_loop.body
    by_cases hlt : it.start.val < it.«end».val
    · step with (Std.core.iter.range.IteratorRange.next_U32_some_spec it hlt)
      step*
    · step with (Std.core.iter.range.IteratorRange.next_U32_none_spec it (by omega))
      step*
  · simp_all

@[step] theorem p_spec :
    specs.p ⦃ z => z.toInt = (curve25519.p : Int) ∧ z.toInt ≠ 0 ⦄ := by
  unfold specs.p
  step*
  norm_num [curve25519.p_eq_numeral, *]

def limbValue {ty : UScalarTy} (xs : List (UScalar ty)) (bits count : Nat) : Int :=
  ∑ j ∈ Finset.range count, (2 : Int) ^ (bits * j) * xs[j]!.val

@[step] theorem limbs_spec (xs : Aeneas.Std.Slice Std.U64) (bits : Std.U32) :
    specs.limbs xs bits ⦃ z => z.toInt = limbValue xs.val bits.val xs.val.length ⦄ := by
  unfold specs.limbs
  step*
  unfold specs.limbs_loop
  apply Std.loop.spec_decr_nat
    (measure := fun p => xs.val.length - p.1.start.val)
    (inv := fun p => p.1.start.val ≤ xs.val.length ∧
      p.1.«end».val = xs.val.length ∧
      p.2.1.toInt = limbValue xs.val bits.val p.1.start.val ∧
      p.2.2.toInt = (2 : Int) ^ (bits.val * p.1.start.val))
  · rintro ⟨it, acc, weight⟩ ⟨hle, hend, hacc, hweight⟩
    dsimp only at hle hend hacc hweight
    unfold specs.limbs_loop.body
    by_cases hlt : it.start.val < it.«end».val
    · step with (Std.core.iter.range.IteratorRange.next_Usize_some_spec it hlt)
      step*
      have hieq : i = it.start := by grind
      subst i
      simp_lists
      all_goals simp_all [limbValue, Finset.sum_range_succ, Nat.mul_add, pow_add]
      all_goals rw [List.getElem?_eq_getElem (by omega)]
      all_goals simp_all
      all_goals omega
    · step with (Std.core.iter.range.IteratorRange.next_Usize_none_spec it (by omega))
      step*
  · simp_all [limbValue]

@[step] theorem field_value_spec (a : field.FieldElement51) :
    specs.field.value a ⦃ z => z.toInt = limbValue a.val 51 5 ⦄ := by
  unfold specs.field.value
  step*

@[step] theorem bounded_spec (a : Std.Array Std.U64 5#usize) (bits : Std.U32) :
    specs.bounded a bits ⦃ b => b = decide (∀ i < 5, a.val[i]!.val < 2 ^ bits.val) ⦄ := by
  have hlen : a.val.length = 5 := by simp
  unfold specs.bounded
  step
  unfold specs.bounded_loop
  apply Std.loop.spec_decr_nat
    (measure := fun it => 5 - it.start.val)
    (inv := fun it => it.start.val ≤ 5 ∧ it.«end».val = 5 ∧
      ∀ i < it.start.val, a.val[i]!.val < 2 ^ bits.val)
  · intro it ⟨hle, hend, hchecked⟩
    unfold specs.bounded_loop.body
    by_cases hlt : it.start.val < it.«end».val
    · step with (Std.core.iter.range.IteratorRange.next_Usize_some_spec it hlt)
      step*
      all_goals
        have hieq : i = it.start := by grind
        subst i
        have hi : it.start.val < a.val.length := by omega
        have hread : a.val[it.start.val]! = a.val[it.start.val] := by
          simp only [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
        simp_all
        norm_cast at b_post
        grind
    · step with (Std.core.iter.range.IteratorRange.next_Usize_none_spec it (by omega))
      step*
  · simp

@[step] theorem field_limbs_lt_spec (a : field.FieldElement51) (bits : Std.U32) :
    specs.field.limbs_lt a bits ⦃ b => b = decide (∀ i < 5, a.val[i]!.val < 2 ^ bits.val) ⦄ := by
  unfold specs.field.limbs_lt
  step*

def byteValue (xs : List Std.U8) (count : Nat) : Int :=
  ∑ j ∈ Finset.range count, (2 : Int) ^ (8 * j) * xs[j]!.val

@[step] theorem bytes_spec (xs : Aeneas.Std.Slice Std.U8) :
    specs.bytes xs ⦃ z => z.toInt = byteValue xs.val xs.val.length ⦄ := by
  unfold specs.bytes
  step*
  unfold specs.bytes_loop
  apply Std.loop.spec_decr_nat
    (measure := fun p => xs.val.length - p.1.start.val)
    (inv := fun p => p.1.start.val ≤ xs.val.length ∧
      p.1.«end».val = xs.val.length ∧
      p.2.1.toInt = byteValue xs.val p.1.start.val ∧
      p.2.2.toInt = (2 : Int) ^ (8 * p.1.start.val))
  · rintro ⟨it, acc, weight⟩ ⟨hle, hend, hacc, hweight⟩
    dsimp only at hle hend hacc hweight
    unfold specs.bytes_loop.body
    by_cases hlt : it.start.val < it.«end».val
    · step with (Std.core.iter.range.IteratorRange.next_Usize_some_spec it hlt)
      step*
      have hieq : i = it.start := by grind
      subst i
      simp_lists
      all_goals simp_all [byteValue, Finset.sum_range_succ, Nat.mul_add, pow_add]
      all_goals rw [List.getElem?_eq_getElem (by omega)]
      all_goals simp_all
      all_goals omega
    · step with (Std.core.iter.range.IteratorRange.next_Usize_none_spec it (by omega))
      step*
  · simp_all [byteValue]

@[step] theorem wide_bounded_spec (a : Std.Array Std.U128 9#usize) (bits : Std.U32) :
    specs.wide_bounded a bits ⦃ b => b = decide (∀ i < 9, a.val[i]!.val < 2 ^ bits.val) ⦄ := by
  have hlen : a.val.length = 9 := by simp
  unfold specs.wide_bounded
  step
  unfold specs.wide_bounded_loop
  apply Std.loop.spec_decr_nat
    (measure := fun it => 9 - it.start.val)
    (inv := fun it => it.start.val ≤ 9 ∧ it.«end».val = 9 ∧
      ∀ i < it.start.val, a.val[i]!.val < 2 ^ bits.val)
  · intro it ⟨hle, hend, hchecked⟩
    unfold specs.wide_bounded_loop.body
    by_cases hlt : it.start.val < it.«end».val
    · step with (Std.core.iter.range.IteratorRange.next_Usize_some_spec it hlt)
      step*
      all_goals
        have hieq : i = it.start := by grind
        subst i
        have hi : it.start.val < a.val.length := by omega
        have hread : a.val[it.start.val]! = a.val[it.start.val] := by
          simp only [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
        simp_all
        norm_cast at b_post
        grind
    · step with (Std.core.iter.range.IteratorRange.next_Usize_none_spec it (by omega))
      step*
  · simp

@[step] theorem wide_spec (xs : Std.Array Std.U128 9#usize) :
    specs.wide xs ⦃ z => z.toInt = limbValue xs.val 52 9 ⦄ := by
  unfold specs.wide
  step*
  unfold specs.wide_loop
  apply Std.loop.spec_decr_nat
    (measure := fun p => 9 - p.1.start.val)
    (inv := fun p => p.1.start.val ≤ 9 ∧
      p.1.«end».val = 9 ∧
      p.2.1.toInt = limbValue xs.val 52 p.1.start.val ∧
      p.2.2.toInt = (2 : Int) ^ (52 * p.1.start.val))
  · rintro ⟨it, acc, weight⟩ ⟨hle, hend, hacc, hweight⟩
    dsimp only at hle hend hacc hweight
    unfold specs.wide_loop.body
    by_cases hlt : it.start.val < it.«end».val
    · step with (Std.core.iter.range.IteratorRange.next_Usize_some_spec it hlt)
      step*
      have hieq : i = it.start := by grind
      subst i
      simp_lists
      all_goals simp_all [limbValue, Finset.sum_range_succ, Nat.mul_add, pow_add]
      all_goals rw [List.getElem?_eq_getElem (by
        have : xs.val.length = 9 := by simp
        omega)]
      all_goals simp_all
      all_goals omega
    · step with (Std.core.iter.range.IteratorRange.next_Usize_none_spec it (by omega))
      step*
  · simp_all [limbValue]


@[step] theorem scalar_value_spec (a : scalar.Scalar52) :
    specs.scalar.value a ⦃ z => z.toInt = limbValue a.val 52 5 ⦄ := by
  unfold specs.scalar.value
  step*

@[step] theorem scalar_limbs_lt_spec (a : scalar.Scalar52) (bits : U32) :
    specs.scalar.limbs_lt a bits ⦃ b => b = decide (a.LimbsLt bits.val) ⦄ := by
  unfold specs.scalar.limbs_lt
  step*

@[step] theorem l_spec : specs.l ⦃ z => z.toInt = (curve25519.L : Int) ⦄ := by
  unfold specs.l
  step*
  norm_num [curve25519.L_eq_numeral, *]

set_option exponentiation.threshold 260 in
@[step] theorem radix_spec : specs.radix ⦃ z => z.toInt = (scalar.montgomeryRadix : Int) ⦄ := by
  unfold specs.radix
  step*
  simp [scalar.montgomeryRadix_def, *]
