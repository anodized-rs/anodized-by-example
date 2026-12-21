module
public import Lean
public import AnodizedModels
import all Aeneas.Std.Core.Cmp
@[expose] public section

open Aeneas Std Result
open anodized_logic.arithmetic (int)
open e04.anodized_logic.arithmetic.int.Insts renaming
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

end Anodized
