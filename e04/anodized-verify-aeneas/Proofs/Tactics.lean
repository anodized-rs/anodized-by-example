module
public import Proofs.Models
@[expose] public section

open Aeneas Std Result e04

namespace Anodized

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

open e04.anodized_logic.arithmetic.int.Insts renaming
  Anodized_logicArithmeticIntOperand → intOperand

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
