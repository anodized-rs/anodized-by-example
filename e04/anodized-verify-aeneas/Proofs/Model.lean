module
public import translation.Funs
public import Mathlib.Data.Nat.Digits.Lemmas
public import Mathlib.Tactic.LinearCombination
public section

/-! Arithmetic representations adapted from the reference fork's
`ForHumans/Specs/Representation/{Array,FieldElement51}` modules.
See e04/LICENSE for the upstream BSD-3-Clause license.
-/

open Aeneas Aeneas.Std

@[expose] def Aeneas.Std.Array.asNat {ty : UScalarTy} {n : Usize} (bits : ℕ) (a : Array (UScalar ty) n) : ℕ :=
  Nat.ofDigits (2 ^ bits) (a.val.map (·.val))

theorem Aeneas.Std.Array.asNat_def {ty : UScalarTy} {n : Usize}
    (bits : Nat) (a : Array (UScalar ty) n) :
    a.asNat bits = Nat.ofDigits (2 ^ bits) (a.val.map (·.val)) := rfl

namespace curve25519
@[expose] def p : Nat := 2 ^ 255 - 19
theorem p_def : p = 2 ^ 255 - 19 := rfl
theorem p_add_nineteen : p + 19 = 2 ^ 255 := by decide
theorem p_eq_numeral :
    p = 57896044618658097711785492504343953926634992332820282019728792003956564819949 := by decide
theorem p_pos : 0 < p := by decide
end curve25519

namespace e04
@[expose] def field.FieldElement51.asNat (a : field.FieldElement51) : Nat := Array.asNat 51 a
abbrev field.FieldElement51.LimbsLt (n : Nat) (a : field.FieldElement51) : Prop :=
  ∀ i < 5, a[i]!.val < 2 ^ n

theorem field.FieldElement51.asNat_def (a : field.FieldElement51) :
    a.asNat = Array.asNat 51 a := rfl
attribute [scalar_tac_simps] field.FieldElement51.LimbsLt
end e04
