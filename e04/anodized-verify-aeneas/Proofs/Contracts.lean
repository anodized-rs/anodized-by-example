module
public import Proofs.SpecModels
@[expose] public section

open Aeneas Std Result e04

namespace Anodized

-- Unfold the generated requires/ensures predicates and their closure calls.
open Lean Elab Command in
run_cmd
  let env ← getEnv
  let some idx := env.getModuleIdx? `translation.Funs | throwError "expected translation.Funs"
  let names := env.header.moduleData[idx.toNat]!.constNames.filter fun
    | n@(.str _ last) => last.startsWith "__anodized_fn_" ||
        (last == "call" && n.toString.contains ".__anodized_fn_")
    | _ => false
  let ids := names.map mkIdent
  elabCommand (← `(attribute [scoped step_simps] $ids:ident*))

attribute [scoped step_simps] e04.anodized.__.eval e04.anodized.__.apply_keep

-- Anodized short-circuits successive checks. Expose each branch to `step`.
theorem bind_if_result {α β : Type} (c : Prop) [Decidable c]
    (x y : Result α) (k : α → Result β) :
    Std.bind (if c then x else y) k = (if c then Std.bind x k else Std.bind y k) := by
  split <;> rfl

attribute [scoped step_simps] ite_true ite_false bind_if_result

-- Shorthand for the extracted contracts used in proofs.
open Lean in
scoped macro "contract " f:ident args:term:max* : term => do
  let .str ns fn := f.getId | Macro.throwError "expected a function name"
  let pre := mkIdent (ns.str ("__anodized_fn_requires_" ++ fn))
  let post := mkIdent (ns.str ("__anodized_fn_ensures_" ++ fn))
  let inputs ← match args.toList with
    | [] => `(())
    | [arg] => pure arg
    | arg :: rest => `(($arg, $(rest.toArray),*))
  `($pre $args* = ok true → $f $args* ⦃ result => $post $args* $inputs result = ok true ⦄)

theorem of_requires_ok {α} {m : Result α} {v : α} {P : Prop} (h : m = ok v)
    (hs : m ⦃ b => b = v → P ⦄) : P := by
  simp only [h, Std.WP.spec_ok] at hs
  exact hs trivial

theorem eq_ok_iff {α} {m : Result α} {v : α} :
    m = ok v ↔ Std.WP.spec m (fun x => x = v) := by
  cases m <;> simp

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
