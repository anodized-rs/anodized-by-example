import translation.FunsExternal

/-!
The model assumes that Anodized's specification integers are equivalent to Lean
`Int`. The step rules specify how the opaque extracted operations act under
this equivalence. Remainder truncates toward zero, following BigInt semantics.
-/

open Aeneas Std Result
open anodized_logic.arithmetic (int)

/-- The assumed equivalence between Anodized specification integers and Lean integers. -/
noncomputable abbrev anodized_logic.arithmetic.int.equivInt : int ≃ Int := Anodized.logic.equivInt

/-- The mathematical integer represented by an Anodized logical integer. -/
noncomputable abbrev anodized_logic.arithmetic.int.toInt (x : int) : Int := int.equivInt x

@[step] theorem int_from_i32_step (x : Std.I32) :
  (int.Insts.CoreConvertFromI32.from x) ⦃ z => z.toInt = x.val ⦄ :=
  Anodized.logic.fromI32_spec x

@[step] theorem int_from_u8_step (x : Std.U8) :
  (int.Insts.CoreConvertFromU8.from x) ⦃ z => z.toInt = (x.val : Int) ⦄ :=
  Anodized.logic.fromU8_spec x

@[step] theorem int_from_u64_step (x : Std.U64) :
  (int.Insts.CoreConvertFromU64.from x) ⦃ z => z.toInt = (x.val : Int) ⦄ :=
  Anodized.logic.fromU64_spec x

@[step] theorem int_eq_int_step (x y : int) :
  (int.Insts.CoreCmpPartialEqint.eq x y) ⦃ b => b = decide (x.toInt = y.toInt) ⦄ :=
  Anodized.logic.eq_spec x y

@[step] theorem int_add_int_step (x y : int) :
  (int.Insts.CoreOpsArithAddintint.add x y) ⦃ z => z.toInt = x.toInt + y.toInt ⦄ :=
  Anodized.logic.add_spec x y

@[step] theorem int_mul_int_step (x y : int) :
  (int.Insts.CoreOpsArithMulintint.mul x y) ⦃ z => z.toInt = x.toInt * y.toInt ⦄ :=
  Anodized.logic.mul_spec x y

@[step] theorem int_mul_assign_i32_step (x : int) (y : Std.I32) :
  (int.Insts.CoreOpsArithMulAssignI32.mul_assign x y) ⦃ z => z.toInt = x.toInt * y.val ⦄ :=
  Anodized.logic.mulAssignI32_spec x y

@[step] theorem int_rem_int_step (x y : int) (h : y.toInt ≠ 0) :
  (int.Insts.CoreOpsArithRemintint.rem x y) ⦃ z => z.toInt = Int.tmod x.toInt y.toInt ⦄ :=
  Anodized.logic.rem_spec x y h

@[step_simps] theorem int_clone_step (x : int) :
  int.Insts.CoreCloneClone.clone x = ok x :=
  Anodized.logic.clone_spec x

@[step] theorem int_ge_int_step (x y : int) :
  (int.Insts.CoreCmpPartialOrdint.ge x y) ⦃ b => b = decide (x.toInt ≥ y.toInt) ⦄ :=
  Anodized.logic.ge_spec x y

@[step] theorem int_lt_int_step (x y : int) :
  (int.Insts.CoreCmpPartialOrdint.lt x y) ⦃ b => b = decide (x.toInt < y.toInt) ⦄ :=
  Anodized.logic.lt_spec x y

@[step] theorem int_sub_i32_step (x : int) (y : Std.I32) :
  (int.Insts.CoreOpsArithSubI32int.sub x y) ⦃ z => z.toInt = x.toInt - y.val ⦄ :=
  Anodized.logic.subI32_spec x y

@[step] theorem i32_mul_int_step (x : Std.I32) (y : int) :
  (I32.Insts.CoreOpsArithMulintint.mul x y) ⦃ z => z.toInt = x.val * y.toInt ⦄ :=
  Anodized.logic.i32Mul_spec x y

@[step] theorem int_from_u128_step (x : Std.U128) :
  (int.Insts.CoreConvertFromU128.from x) ⦃ z => z.toInt = (x.val : Int) ⦄ :=
  Anodized.logic.fromU128_spec x

@[step] theorem int_ne_int_step (x y : int) :
  (int.Insts.CoreCmpPartialEqint.ne x y) ⦃ b => b = decide (x.toInt ≠ y.toInt) ⦄ :=
  Anodized.logic.ne_spec x y

@[step] theorem int_le_int_step (x y : int) :
  (int.Insts.CoreCmpPartialOrdint.le x y) ⦃ b => b = decide (x.toInt ≤ y.toInt) ⦄ :=
  Anodized.logic.le_spec x y

@[step] theorem int_add_i32_step (x : int) (y : Std.I32) :
  (int.Insts.CoreOpsArithAddI32int.add x y) ⦃ z => z.toInt = x.toInt + y.val ⦄ :=
  Anodized.logic.addI32_spec x y
