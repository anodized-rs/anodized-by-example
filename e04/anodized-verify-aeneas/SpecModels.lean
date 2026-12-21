module
public import AnodizedModel
public import Arithmetic.Scalar.Model
@[expose] public section

open Aeneas Std Result
open e04

/-! Interpret the executable Rust spec helpers. -/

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
  step*
  unfold model.bounded_loop
  check_bounds a.val width bits.val using model.bounded_loop.body

@[step] theorem wide_bounded_spec (a : Std.Array Std.U128 9#usize) (bits : Std.U32) :
    model.wide_bounded a bits ⦃ b => b = decide (∀ i < 9, a.val[i]!.val < 2 ^ bits.val) ⦄ := by
  unfold model.wide_bounded
  step*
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
    simpa [List.zip, List.zipWith, core.cmp.PartialEqU64,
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

-- Keep digit sums symbolic while matching the backend arithmetic.
attribute [irreducible] limbValue

namespace Anodized

attribute [scoped step_simps] field_model.value scalar_model.value field_model.limbs_lt scalar_model.limbs_lt

theorem asNat_eq_limbValue {ty : UScalarTy} {n : Usize} (a : Std.Array (UScalar ty) n) (bits : Nat) :
    a.asNat bits = limbValue a.val bits n.val := by
  simp [limbValue, Array.asNat_eq_sum, Array.getElem!_Nat_eq]

/-- Convert values in executable predicates to the natural-number representations used by
the arithmetic theorems. Rust's signed remainder agrees with modulo on these operands. -/
scoped macro "contract_arith" : tactic => `(tactic| set_option exponentiation.threshold 520 in (
  simp_all +contextual [asNat_eq_limbValue,
    field.FieldElement51.asNat_def, scalar.Scalar52.asNat_def, field.FieldElement51.LimbsLt,
    scalar.Scalar52.LimbsLt, Array.getElem!_Nat_eq, getElem!_pos, curve25519.p_eq_numeral,
    curve25519.L_eq_numeral, scalar.montgomeryRadix_def, pow_two, Nat.mul_assoc]
  all_goals try simp (disch := positivity) only [Int.tmod_eq_emod_of_nonneg] at *
  all_goals try norm_cast at *
  all_goals first | assumption | (repeat' constructor) <;> assumption | omega | grind))

scoped macro "read_contract" h:term : tactic => `(tactic|(
  apply of_requires_ok $h
  step* <;> contract_arith))

scoped macro "check_contract" : tactic => `(tactic|(
  rw [eq_ok_iff]
  step* <;> contract_arith))

open anodized_logic.arithmetic (int)
open e04.anodized_logic.arithmetic.int.Insts renaming
  Anodized_logicArithmeticIntOperand → intOperand

theorem int_ok {m : Result int} {v : Int} (h : m ⦃ x => x.toInt = v ⦄) :
    m = ok (logic.equivInt.symm v) := by
  cases m <;> simp [int.toInt] at *
  exact (Equiv.eq_symm_apply _).mpr h

theorem bool_ok {m : Result Bool} {v : Bool} (h : m ⦃ x => x = v ⦄) : m = ok v := by
  exact eq_ok_iff.mpr h

theorem int_value (v : Int) : (logic.equivInt.symm v).toInt = v := logic.equivInt.apply_symm_apply v

theorem ok_if (c : Prop) [Decidable c] (t : Result Bool) :
    (if c then t else ok false) = ok true ↔ c ∧ t = ok true := by split <;> simp_all

theorem int_ok' {m : Result int} {v : Int} {p : int → Prop} (h : m ⦃ x => x.toInt = v ∧ p x ⦄) :
    m = ok (logic.equivInt.symm v) := int_ok (Std.WP.spec_mono h (fun _ hx => hx.1))

theorem rem_ok (x y : Nat) (hy : y ≠ 0) :
    int.Insts.CoreOpsArithRemRint.rem intOperand (logic.equivInt.symm x) (logic.equivInt.symm y) =
      ok (logic.equivInt.symm (↑(x % y))) := by
  have h := int_ok (logic.rem_spec intOperand (logic.equivInt.symm x) (logic.equivInt.symm y)
    (by simp [hy]))
  simpa [Int.tmod_eq_emod_of_nonneg (Int.natCast_nonneg _)] using h

theorem limbValue_full {ty : UScalarTy} {n : Usize} (a : Std.Array (UScalar ty) n)
    (bits count : Nat) (hc : count = n.val) :
    limbValue a.val bits count = a.asNat bits := by rw [hc, asNat_eq_limbValue]

/- Evaluate extracted predicates as propositions so arithmetic proofs can use a
callee's Rust contract directly. -/
open Lean.Parser.Tactic in
scoped macro "simp_contract" loc:(location)? : tactic => `(tactic|
  simp (disch := first | rfl | decide) only [step_simps, Std.lift, Std.WP.spec_ok,
    bool_ok (bounded_spec _ _), bool_ok (wide_bounded_spec _ _),
    int_ok (logic.fromU64_spec _), int_ok (logic.fromU128_spec _),
    int_ok (limbs_spec _ _), int_ok (wide_spec _), bool_ok (logic.eq_spec _ _),
    int_ok (logic.mul_spec intOperand _ _), int_ok (logic.add_spec intOperand _ _),
    int_ok (logic.i32Mul_spec _ _), int_ok (logic.pow_spec _ _), int_ok (logic.fromI32_spec _),
    int_ok' p_spec, int_ok' radix_spec, int_ok l_spec, rem_ok,
    bool_ok (int_lt_int_step _ _), bool_ok (int_le_int_step _ _),
    int_value, ok_if, decide_eq_true_eq, Bool.false_eq_true, true_implies,
    Array.val_to_slice, Array.length_eq, UScalar.ofNatCore_val_eq,
    IScalar.ofInt_val_eq, ← Nat.cast_ofNat (R := Int),
    ← Int.natCast_mul, ← Int.natCast_add, ← Int.natCast_pow,
    Int.ofNat_inj, Int.ofNat_lt, Int.ofNat_le,
    ← Array.getElem!_Nat_eq, limbValue_full,
    ← scalar.Scalar52.asNat_def, ← field.FieldElement51.asNat_def,
    field.sixteen_p, scalar.zero, constants.order, constants.r, constants.rr] $[$loc]?)

scoped macro "have_contract " h:ident " := " rule:term : tactic => `(tactic|(
  have $h := $rule
  simp_contract at $h:ident))

end Anodized
