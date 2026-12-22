module
public import Lean
public import AnodizedModels
import all Aeneas.Std.Core.Cmp
@[expose] public section

open Aeneas Std Result
open anodized_logic.arithmetic (int)
open e04.anodized_logic.arithmetic.int.Insts renaming
  Anodized_logicArithmeticIntOperand → intOperand,
  CoreCmpPartialEqint → intEq,
  CoreCmpPartialOrdint → intOrd

namespace Anodized

-- Register the model's laws with Aeneas.
@[step_simps] abbrev int_clone_step := logic.clone_spec
@[step] abbrev int_from_i32_step := logic.fromI32_spec
@[step] abbrev int_from_u8_step := logic.fromU8_spec
@[step] abbrev int_from_u64_step := logic.fromU64_spec
@[step] abbrev int_from_u128_step := logic.fromU128_spec
@[step] abbrev int_eq_int_step := logic.eq_spec
@[step] abbrev int_add_step := @logic.add_spec
@[step] abbrev int_sub_step := @logic.sub_spec
@[step] abbrev int_mul_step := @logic.mul_spec
@[step] abbrev int_mul_assign_step := @logic.mulAssign_spec
@[step] abbrev int_rem_step := @logic.rem_spec
@[step] abbrev i32_mul_int_step := logic.i32Mul_spec
@[step] abbrev u64_mul_int_step := logic.u64Mul_spec
@[step] abbrev int_pow_u32_step := logic.pow_spec

-- Derive the comparison rules from Rust's default trait methods.
@[step] theorem int_ne_int_step (x y : int) :
    core.cmp.PartialEq.ne.trait_default intEq x y ⦃ b => b = decide (x.toInt ≠ y.toInt) ⦄ := by
  unfold core.cmp.PartialEq.ne.trait_default core.cmp.PartialEq.ne.default
  apply Std.WP.spec_bind (logic.eq_spec x y)
  rintro _ rfl
  rw [Std.WP.spec_ok]
  simp [int.toInt]

@[step] theorem int_lt_int_step (x y : int) :
    core.cmp.PartialOrd.lt.trait_default intOrd x y ⦃ b => b = decide (x.toInt < y.toInt) ⦄ := by
  simp [core.cmp.PartialOrd.lt.trait_default, core.cmp.PartialOrd.lt.default,
    core.cmp.PartialOrd.lt_body, logic.partial_cmp_spec, int.toInt, Int.compare_eq_lt]

@[step] theorem int_le_int_step (x y : int) :
    core.cmp.PartialOrd.le.trait_default intOrd x y ⦃ b => b = decide (x.toInt ≤ y.toInt) ⦄ := by
  simp [core.cmp.PartialOrd.le.trait_default, core.cmp.PartialOrd.le.default,
    core.cmp.PartialOrd.le_body, logic.partial_cmp_spec, int.toInt, Int.compare_eq_lt]
  rw [Bool.eq_iff_iff]
  simp [_root_.le_iff_lt_or_eq]

@[step] theorem int_ge_int_step (x y : int) :
    core.cmp.PartialOrd.ge.trait_default intOrd x y ⦃ b => b = decide (x.toInt ≥ y.toInt) ⦄ := by
  simp [core.cmp.PartialOrd.ge.trait_default, core.cmp.PartialOrd.ge.default,
    core.cmp.PartialOrd.ge_body, logic.partial_cmp_spec, int.toInt, Int.compare_eq_gt]
  rw [Bool.eq_iff_iff]
  simp [_root_.le_iff_lt_or_eq, @eq_comm _ x y]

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

end Anodized
