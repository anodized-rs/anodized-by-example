module
public import Lean
public import translation.Funs
import all Aeneas.Std.Core.Cmp
@[expose] public section

/-!
Aeneas declares the external integer type and functions in the generated translation.
`Anodized.logic` supplies their semantics for the operand types used by e04.
The integer remainder follows Rust's truncation toward zero.
-/

open Aeneas Std Result
open anodized_logic.arithmetic (int)

-- Aeneas uses one namespace per translation, so Anodized's trait implementations
-- and spec helpers appear under `e04` even though they come from dependencies.
-- See https://github.com/AeneasVerif/aeneas/issues/1581 for separate crate translation.
open e04.anodized_logic.arithmetic (IntOperand)
open e04.anodized_logic.arithmetic.int.Insts renaming
  Anodized_logicArithmeticIntOperand → intOperand,
  CoreCmpPartialEqint → intEq,
  CoreCmpPartialOrdint → intOrd
open e04.I32.Insts renaming Anodized_logicArithmeticIntOperand → i32Operand
open e04.U128.Insts renaming Anodized_logicArithmeticIntOperand → u128Operand

/-- The integer value returned by an extracted operand's `as_int` method. -/
class ModelsIntOperand (equivInt : int ≃ Int) {R : Type} (op : IntOperand R)
    (value : outParam (R → Int)) : Prop where
  asInt_spec (x : R) :
    op.as_int x ⦃ v => equivInt (match v with | .Borrowed i | .Owned i => i) = value x ⦄

/-- The laws relating the extracted Anodized operations to Lean integers. -/
structure AnodizedIntModel where
  equivInt : int ≃ Int
  int_spec : ModelsIntOperand equivInt intOperand equivInt
  i32_spec : ModelsIntOperand equivInt i32Operand (fun x => x.val)
  u128_spec : ModelsIntOperand equivInt u128Operand (fun x => x.val)
  clone_spec (x : int) :
    int.Insts.CoreCloneClone.clone x = ok x
  fromI32_spec (x : Std.I32) :
    int.Insts.CoreConvertFromI32.from x ⦃ z => equivInt z = x.val ⦄
  fromU8_spec (x : Std.U8) :
    int.Insts.CoreConvertFromU8.from x ⦃ z => equivInt z = (x.val : Int) ⦄
  fromU64_spec (x : Std.U64) :
    int.Insts.CoreConvertFromU64.from x ⦃ z => equivInt z = (x.val : Int) ⦄
  fromU128_spec (x : Std.U128) :
    int.Insts.CoreConvertFromU128.from x ⦃ z => equivInt z = (x.val : Int) ⦄
  eq_spec (x y : int) :
    int.Insts.CoreCmpPartialEqint.eq x y ⦃ b => b = decide (equivInt x = equivInt y) ⦄
  partial_cmp_spec (x y : int) :
    int.Insts.CoreCmpPartialOrdint.partial_cmp x y = ok (some (compare (equivInt x) (equivInt y)))
  add_spec {R : Type} (op : IntOperand R) {value : R → Int}
      [ModelsIntOperand equivInt op value] (x : int) (y : R) :
    int.Insts.CoreOpsArithAddRint.add op x y ⦃ z => equivInt z = equivInt x + value y ⦄
  sub_spec {R : Type} (op : IntOperand R) {value : R → Int}
      [ModelsIntOperand equivInt op value] (x : int) (y : R) :
    int.Insts.CoreOpsArithSubRint.sub op x y ⦃ z => equivInt z = equivInt x - value y ⦄
  mul_spec {R : Type} (op : IntOperand R) {value : R → Int}
      [ModelsIntOperand equivInt op value] (x : int) (y : R) :
    int.Insts.CoreOpsArithMulRint.mul op x y ⦃ z => equivInt z = equivInt x * value y ⦄
  mulAssign_spec {R : Type} (op : IntOperand R) {value : R → Int}
      [ModelsIntOperand equivInt op value] (x : int) (y : R) :
    int.Insts.CoreOpsArithMulAssign.mul_assign op x y ⦃ z => equivInt z = equivInt x * value y ⦄
  rem_spec {R : Type} (op : IntOperand R) {value : R → Int}
      [ModelsIntOperand equivInt op value] (x : int) (y : R) (h : value y ≠ 0) :
    int.Insts.CoreOpsArithRemRint.rem op x y ⦃ z => equivInt z = Int.tmod (equivInt x) (value y) ⦄
  i32Mul_spec (x : Std.I32) (y : int) :
    I32.Insts.CoreOpsArithMulintint.mul x y ⦃ z => equivInt z = x.val * equivInt y ⦄
  u64Mul_spec (x : Std.U64) (y : int) :
    U64.Insts.CoreOpsArithMulintint.mul x y ⦃ z => equivInt z = (x.val : Int) * equivInt y ⦄
  pow_spec (x : int) (k : Std.U32) :
    anodized_logic.arithmetic.int_methods.int.pow e04.U32.Insts.Anodized_logicArithmeticNatOperand x k
      ⦃ z => equivInt z = equivInt x ^ k.val ⦄

/-- Trusted interpretation of the external declarations. -/
axiom Anodized.logic : AnodizedIntModel

noncomputable abbrev anodized_logic.arithmetic.int.toInt (x : int) : Int :=
  Anodized.logic.equivInt x

namespace Anodized

instance : ModelsIntOperand logic.equivInt intOperand logic.equivInt := logic.int_spec
instance : ModelsIntOperand logic.equivInt i32Operand (fun x => x.val) := logic.i32_spec
instance : ModelsIntOperand logic.equivInt u128Operand (fun x => x.val) := logic.u128_spec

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

-- The complete, independently stated types are checked in Obligations.lean.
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

end Anodized
