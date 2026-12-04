import Contracts.Common
import Arithmetic.ConditionalAssign
import Arithmetic.ConditionalSwap
import Arithmetic.ConditionalNegate
import Arithmetic.ConditionalSelect
import Arithmetic.Scalar.Shr1Assign
import Arithmetic.Scalar.ConditionalAddL
import Arithmetic.Scalar.Zero

open Aeneas Std Result e04

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
set_option exponentiation.threshold 520
attribute [local step_simps] e04.anodized.__.eval e04.anodized.__.eval_once e04.anodized.__.apply_keep

anodized_contract e04.specs.scalar.shr1_assign

theorem fn_pre_implies_post_specs_scalar_shr1_assign :
  ∀ (a : scalar.Scalar52),
    specs.scalar.__anodized_fn_requires_shr1_assign a = ok true →
    specs.scalar.shr1_assign a ⦃ result =>
      specs.scalar.__anodized_fn_ensures_shr1_assign a result = ok true ⦄ := by
  intro a h
  have ha_limbs : a.LimbsLt 52 := by read_contract h
  unfold specs.scalar.shr1_assign
  step with scalar.Scalar52.shr1_assign_spec as ⟨result, hvalue, hcarry, hbound⟩
  obtain ⟨carry, r⟩ := result
  check_contract

anodized_contract e04.specs.scalar.index

theorem fn_pre_implies_post_specs_scalar_index :
  ∀ (a : scalar.Scalar52) (index : Std.Usize),
    specs.scalar.__anodized_fn_requires_index a index = ok true →
    specs.scalar.index a index ⦃ result =>
      specs.scalar.__anodized_fn_ensures_index a index result = ok true ⦄ := by
  intro a index h
  have hindex : index.val < 5 := by read_contract h
  unfold specs.scalar.index
  step with scalar.Scalar52.Insts.CoreOpsIndexIndexUsizeU64.index_spec
  check_contract

anodized_contract e04.specs.scalar.index_mut

theorem fn_pre_implies_post_specs_scalar_index_mut :
  ∀ (a : scalar.Scalar52) (index : Std.Usize) (new : Std.U64),
    specs.scalar.__anodized_fn_requires_index_mut a index new = ok true →
    specs.scalar.index_mut a index new ⦃ result =>
      specs.scalar.__anodized_fn_ensures_index_mut a index new result = ok true ⦄ := by
  intro a index new h
  have hindex : index.val < 5 := by read_contract h
  unfold specs.scalar.index_mut
  step with scalar.Scalar52.Insts.CoreOpsIndexIndexMutUsizeU64.index_mut_spec
  simp only [*]
  check_contract

anodized_contract e04.specs.scalar.zero

theorem fn_pre_implies_post_specs_scalar_zero :
  specs.scalar.__anodized_fn_requires_zero = ok true →
    specs.scalar.zero ⦃ result =>
      specs.scalar.__anodized_fn_ensures_zero result = ok true ⦄ := by
  intro _
  unfold specs.scalar.zero
  obtain ⟨hv, hb⟩ := scalar.Scalar52.ZERO_spec
  simp only [Std.WP.spec_ok]
  check_contract

attribute [local step_simps] specs.field.same

local macro "check_choice" : tactic => `(tactic|(
  rw [eq_ok_iff]
  step*
  all_goals try simp_all
  all_goals step* <;> contract_arith))

anodized_contract e04.specs.field.conditional_select

theorem fn_pre_implies_post_specs_field_conditional_select :
  ∀ (a : field.FieldElement51) (b : field.FieldElement51) (choice : subtle.Choice),
    specs.field.__anodized_fn_requires_conditional_select a b choice = ok true →
    specs.field.conditional_select a b choice ⦃ result =>
      specs.field.__anodized_fn_ensures_conditional_select a b choice result = ok true ⦄ := by
  intro a b choice h
  have hchoice : choice.IsValid := by read_contract h
  unfold specs.field.conditional_select
  step with field.FieldElement51.Insts.SubtleConditionallySelectable.conditional_select_spec as ⟨r, hzero, hone⟩
  rcases hchoice with hc | hc
  · specialize hzero hc
    check_choice
  · specialize hone hc
    check_choice

anodized_contract e04.specs.field.conditional_assign

theorem fn_pre_implies_post_specs_field_conditional_assign :
  ∀ (a : field.FieldElement51) (b : field.FieldElement51) (choice : subtle.Choice),
    specs.field.__anodized_fn_requires_conditional_assign a b choice = ok true →
    specs.field.conditional_assign a b choice ⦃ result =>
      specs.field.__anodized_fn_ensures_conditional_assign a b choice result = ok true ⦄ := by
  intro a b choice h
  have hchoice : choice.IsValid := by read_contract h
  unfold specs.field.conditional_assign
  step with field.FieldElement51.Insts.SubtleConditionallySelectable.conditional_assign_spec as ⟨r, hzero, hone⟩
  rcases hchoice with hc | hc
  · specialize hzero hc
    check_choice
  · specialize hone hc
    check_choice

anodized_contract e04.specs.field.conditional_swap

theorem fn_pre_implies_post_specs_field_conditional_swap :
  ∀ (a : field.FieldElement51) (b : field.FieldElement51) (choice : subtle.Choice),
    specs.field.__anodized_fn_requires_conditional_swap a b choice = ok true →
    specs.field.conditional_swap a b choice ⦃ result =>
      specs.field.__anodized_fn_ensures_conditional_swap a b choice result = ok true ⦄ := by
  intro a b choice h
  have hchoice : choice.IsValid := by read_contract h
  unfold specs.field.conditional_swap
  step with field.FieldElement51.Insts.SubtleConditionallySelectable.conditional_swap_spec as ⟨result, hzero, hone⟩
  obtain ⟨r, s⟩ := result
  rcases hchoice with hc | hc
  · specialize hzero hc
    check_choice
  · specialize hone hc
    check_choice

anodized_contract e04.specs.field.conditional_negate

theorem fn_pre_implies_post_specs_field_conditional_negate :
  ∀ (a : field.FieldElement51) (choice : subtle.Choice),
    specs.field.__anodized_fn_requires_conditional_negate a choice = ok true →
    specs.field.conditional_negate a choice ⦃ result =>
      specs.field.__anodized_fn_ensures_conditional_negate a choice result = ok true ⦄ := by
  intro a choice h
  obtain ⟨ha_limbs, hchoice⟩ : field.FieldElement51.LimbsLt 54 a ∧ choice.IsValid := by read_contract h
  unfold specs.field.conditional_negate
  step with field.FieldElement51.conditional_negate_spec as ⟨r, hzero, hone⟩
  rcases hchoice with hc | hc
  · specialize hzero hc
    check_choice
  · specialize hone hc
    check_choice

anodized_contract e04.specs.scalar.conditional_add_l

theorem fn_pre_implies_post_specs_scalar_conditional_add_l :
  ∀ (a : scalar.Scalar52) (condition : subtle.Choice),
    specs.scalar.__anodized_fn_requires_conditional_add_l a condition = ok true →
    specs.scalar.conditional_add_l a condition ⦃ result =>
      specs.scalar.__anodized_fn_ensures_conditional_add_l a condition result = ok true ⦄ := by
  intro a condition h
  obtain ⟨ha_limbs, hchoice⟩ : a.LimbsLt 52 ∧ condition.IsValid := by read_contract h
  unfold specs.scalar.conditional_add_l
  step with scalar.Scalar52.conditional_add_l_spec as ⟨result, hzero, hone, hbound⟩
  obtain ⟨carry, r⟩ := result
  rcases hchoice with hc | hc
  · specialize hzero hc
    check_choice
  · specialize hone hc
    rw [eq_ok_iff]
    step as ⟨byte, hbyte⟩
    simp only [hbyte, hc, show (1#u8) ≠ 0#u8 by decide, ite_false]
    step*
    · rw [x_post, scalar.montgomeryRadix_def]
      norm_num
    · dsimp only at hone hbound
      simp only [*, limbValue_asNat, ← scalar.Scalar52.asNat_def, Bool.true_and,
        Bool.and_eq_true, decide_eq_true_eq]
      rw [← Int.natCast_add, ← Int.ofNat_tmod]
      exact ⟨rfl, hbound⟩
