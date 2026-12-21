module
public import translation.Funs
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
  Anodized_logicArithmeticIntOperand → intOperand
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

end Anodized
