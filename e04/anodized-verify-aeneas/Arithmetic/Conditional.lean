module
public import Arithmetic.Model
public section

open Aeneas Std Result
open e04.conditional (Choice)
open e04.U64.Insts.E04ConditionalConditionallySelectable

/-- The behavior of the local choice type and its limb operations. -/
structure ChoiceSpec : Prop where
  unwrap_u8 (c : Choice) :
    c.unwrap_u8 ⦃ b => b = (if c.flag then 1#u8 else 0#u8) ⦄
  fromBool (b : Bool) :
    Choice.Insts.CoreConvertFromBool.from b ⦃ c => c.flag = b ⦄
  select (a b : Std.U64) (c : Choice) :
    conditional_select a b c ⦃ r => (c.flag = false → r = a) ∧ (c.flag = true → r = b) ⦄
  assign (a b : Std.U64) (c : Choice) :
    conditional_assign a b c ⦃ r => (c.flag = false → r = a) ∧ (c.flag = true → r = b) ⦄
  swap (a b : Std.U64) (c : Choice) :
    conditional_swap a b c
      ⦃ x y => (c.flag = false → x = a ∧ y = b) ∧ (c.flag = true → x = b ∧ y = a) ⦄

private theorem mask_and (x : BitVec 64) : 0xffff_ffff_ffff_ffff#64 &&& x = x :=
  BitVec.allOnes_and

private theorem select_spec (a b : Std.U64) (c : Choice) :
    conditional_select a b c ⦃ r => (c.flag = false → r = a) ∧ (c.flag = true → r = b) ⦄ := by
  obtain ⟨flag⟩ := c
  cases flag
  all_goals simp [conditional_select, core.hint.black_box, Std.lift, UScalar.eq_equiv_bv_eq]
  rw [mask_and]
  simp [← BitVec.xor_assoc]

/-- The extracted Rust implementation satisfies the choice spec. -/
theorem RustAx.choice : ChoiceSpec where
  unwrap_u8 c := by
    obtain ⟨flag⟩ := c
    cases flag <;> simp [Choice.unwrap_u8] <;> decide
  fromBool b := by simp [Choice.Insts.CoreConvertFromBool.from]
  select := select_spec
  assign := select_spec
  swap a b c := by
    obtain ⟨flag⟩ := c
    cases flag
    all_goals simp [conditional_swap, conditional_select, core.hint.black_box, Std.lift, UScalar.eq_equiv_bv_eq]
    rw [mask_and]
    constructor
    · simp [← BitVec.xor_assoc]
    · rw [BitVec.xor_comm a.bv b.bv]
      simp [← BitVec.xor_assoc]

-- Register the five projections so Aeneas can apply them at call sites.
namespace e04.conditional.Choice
@[step] abbrev unwrap_u8_spec := RustAx.choice.unwrap_u8
@[step] abbrev from_spec := RustAx.choice.fromBool
end e04.conditional.Choice

namespace e04.U64.Insts.E04ConditionalConditionallySelectable
@[step] abbrev select_spec := RustAx.choice.select
@[step] abbrev assign_spec := RustAx.choice.assign
@[step] abbrev swap_spec := RustAx.choice.swap
end e04.U64.Insts.E04ConditionalConditionallySelectable
