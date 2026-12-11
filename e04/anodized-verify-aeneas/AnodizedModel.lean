module
public import Aeneas
@[expose] public section

open Aeneas Std Result

/-- The external integer type, the operations used by e04, and their specifications. -/
structure AnodizedIntModel where
  int : Type
  equivInt : int ≃ Int
  clone : int → Result int
  fromI32 : Std.I32 → Result int
  fromU8 : Std.U8 → Result int
  fromU64 : Std.U64 → Result int
  fromU128 : Std.U128 → Result int
  eq : int → int → Result Bool
  ne : int → int → Result Bool
  lt : int → int → Result Bool
  le : int → int → Result Bool
  ge : int → int → Result Bool
  add : int → int → Result int
  mul : int → int → Result int
  rem : int → int → Result int
  addI32 : int → Std.I32 → Result int
  subI32 : int → Std.I32 → Result int
  i32Mul : Std.I32 → int → Result int
  mulAssignI32 : int → Std.I32 → Result int

  clone_spec (x : int) :
    clone x = ok x
  fromI32_spec (x : Std.I32) :
    fromI32 x ⦃ z => equivInt z = x.val ⦄
  fromU8_spec (x : Std.U8) :
    fromU8 x ⦃ z => equivInt z = (x.val : Int) ⦄
  fromU64_spec (x : Std.U64) :
    fromU64 x ⦃ z => equivInt z = (x.val : Int) ⦄
  fromU128_spec (x : Std.U128) :
    fromU128 x ⦃ z => equivInt z = (x.val : Int) ⦄
  eq_spec (x y : int) :
    eq x y ⦃ b => b = decide (equivInt x = equivInt y) ⦄
  ne_spec (x y : int) :
    ne x y ⦃ b => b = decide (equivInt x ≠ equivInt y) ⦄
  lt_spec (x y : int) :
    lt x y ⦃ b => b = decide (equivInt x < equivInt y) ⦄
  le_spec (x y : int) :
    le x y ⦃ b => b = decide (equivInt x ≤ equivInt y) ⦄
  ge_spec (x y : int) :
    ge x y ⦃ b => b = decide (equivInt x ≥ equivInt y) ⦄
  add_spec (x y : int) :
    add x y ⦃ z => equivInt z = equivInt x + equivInt y ⦄
  mul_spec (x y : int) :
    mul x y ⦃ z => equivInt z = equivInt x * equivInt y ⦄
  rem_spec (x y : int) (h : equivInt y ≠ 0) :
    rem x y ⦃ z => equivInt z = Int.tmod (equivInt x) (equivInt y) ⦄
  addI32_spec (x : int) (y : Std.I32) :
    addI32 x y ⦃ z => equivInt z = equivInt x + y.val ⦄
  subI32_spec (x : int) (y : Std.I32) :
    subI32 x y ⦃ z => equivInt z = equivInt x - y.val ⦄
  i32Mul_spec (x : Std.I32) (y : int) :
    i32Mul x y ⦃ z => equivInt z = x.val * equivInt y ⦄
  mulAssignI32_spec (x : int) (y : Std.I32) :
    mulAssignI32 x y ⦃ z => equivInt z = equivInt x * y.val ⦄

/-- Trusted model of the Anodized integer operations used by the extracted contracts. -/
axiom Anodized.logic : AnodizedIntModel
