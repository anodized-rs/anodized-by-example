import Contracts.Common
import Arithmetic.Square
import Arithmetic.Pow2k
import Arithmetic.Square2
import Arithmetic.Add
import Arithmetic.SubAssign
import Arithmetic.MulAssign
import Arithmetic.Neg
import Arithmetic.FromBytes
import Arithmetic.One
import Arithmetic.Zero
import Arithmetic.MinusOne

open Aeneas Std Result e04

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
set_option exponentiation.threshold 520
attribute [local step_simps] e04.anodized.__.eval e04.anodized.__.eval_once e04.anodized.__.apply_keep

anodized_contract e04.field.FieldElement51.pow2k

theorem fn_pre_implies_post_field_FieldElement51_pow2k :
  ∀ (self : field.FieldElement51) (k : Std.U32),
    field.FieldElement51.__anodized_fn_requires_pow2k self k = ok true →
    field.FieldElement51.pow2k self k ⦃ result =>
      field.FieldElement51.__anodized_fn_ensures_pow2k self k result = ok true ⦄ := by
  intro self k h
  obtain ⟨hk, hself_limbs⟩ : 0 < k.val ∧ field.FieldElement51.LimbsLt 54 self := by read_contract h
  step with field.FieldElement51.pow2k_spec
  check_contract

anodized_contract e04.field.FieldElement51.square

theorem fn_pre_implies_post_field_FieldElement51_square :
  ∀ (self : field.FieldElement51),
    field.FieldElement51.__anodized_fn_requires_square self = ok true →
    field.FieldElement51.square self ⦃ result =>
      field.FieldElement51.__anodized_fn_ensures_square self result = ok true ⦄ := by
  intro self h
  have hself_limbs : field.FieldElement51.LimbsLt 54 self := by read_contract h
  step with field.FieldElement51.square_spec
  check_contract

anodized_contract e04.field.FieldElement51.square2

theorem fn_pre_implies_post_field_FieldElement51_square2 :
  ∀ (self : field.FieldElement51),
    field.FieldElement51.__anodized_fn_requires_square2 self = ok true →
    field.FieldElement51.square2 self ⦃ result =>
      field.FieldElement51.__anodized_fn_ensures_square2 self result = ok true ⦄ := by
  intro self h
  have hself_limbs : field.FieldElement51.LimbsLt 54 self := by read_contract h
  step with field.FieldElement51.square2_spec
  check_contract

anodized_contract e04.field.square_limbs

theorem fn_pre_implies_post_field_square_limbs :
  ∀ (a : Aeneas.Std.Array Std.U64 5#usize),
    field.__anodized_fn_requires_square_limbs a = ok true →
    field.square_limbs a ⦃ result =>
      field.__anodized_fn_ensures_square_limbs a result = ok true ⦄ := by
  intro a h
  have ha_limbs : field.FieldElement51.LimbsLt 54 a := by read_contract h
  step with field.square_limbs_spec
  check_contract

anodized_contract e04.specs.field.from_limbs

theorem fn_pre_implies_post_specs_field_from_limbs :
  ∀ (input : Aeneas.Std.Array Std.U64 5#usize),
    specs.field.__anodized_fn_requires_from_limbs input = ok true →
    specs.field.from_limbs input ⦃ result =>
      specs.field.__anodized_fn_ensures_from_limbs input result = ok true ⦄ := by
  intro input _
  unfold specs.field.from_limbs
  step with field.FieldElement51.from_limbs_spec as ⟨r, hr⟩
  subst r
  check_contract

anodized_contract e04.specs.field.from_bytes

theorem fn_pre_implies_post_specs_field_from_bytes :
  ∀ (input : Aeneas.Std.Array Std.U8 32#usize),
    specs.field.__anodized_fn_requires_from_bytes input = ok true →
    specs.field.from_bytes input ⦃ result =>
      specs.field.__anodized_fn_ensures_from_bytes input result = ok true ⦄ := by
  intro input _
  unfold specs.field.from_bytes
  step with field.FieldElement51.from_bytes_spec
  check_contract

anodized_contract e04.specs.field.add

theorem fn_pre_implies_post_specs_field_add :
  ∀ (a : field.FieldElement51) (b : field.FieldElement51),
    specs.field.__anodized_fn_requires_add a b = ok true →
    specs.field.add a b ⦃ result =>
      specs.field.__anodized_fn_ensures_add a b result = ok true ⦄ := by
  intro a b h
  obtain ⟨ha_limbs, hb_limbs⟩ :
      field.FieldElement51.LimbsLt 54 a ∧ field.FieldElement51.LimbsLt 54 b := by read_contract h
  unfold specs.field.add
  step with Shared0FieldElement51.Insts.CoreOpsArithAddSharedAFieldElement51FieldElement51.add_spec
  check_contract

anodized_contract e04.specs.field.sub

theorem fn_pre_implies_post_specs_field_sub :
  ∀ (a : field.FieldElement51) (b : field.FieldElement51),
    specs.field.__anodized_fn_requires_sub a b = ok true →
    specs.field.sub a b ⦃ result =>
      specs.field.__anodized_fn_ensures_sub a b result = ok true ⦄ := by
  intro a b h
  obtain ⟨ha_limbs, hb_limbs⟩ :
      field.FieldElement51.LimbsLt 54 a ∧ field.FieldElement51.LimbsLt 54 b := by read_contract h
  unfold specs.field.sub
  step with Shared0FieldElement51.Insts.CoreOpsArithSubSharedAFieldElement51FieldElement51.sub_spec
  check_contract

anodized_contract e04.specs.field.mul

theorem fn_pre_implies_post_specs_field_mul :
  ∀ (a : field.FieldElement51) (b : field.FieldElement51),
    specs.field.__anodized_fn_requires_mul a b = ok true →
    specs.field.mul a b ⦃ result =>
      specs.field.__anodized_fn_ensures_mul a b result = ok true ⦄ := by
  intro a b h
  obtain ⟨ha_limbs, hb_limbs⟩ :
      field.FieldElement51.LimbsLt 54 a ∧ field.FieldElement51.LimbsLt 54 b := by read_contract h
  unfold specs.field.mul
  step with Shared0FieldElement51.Insts.CoreOpsArithMulSharedAFieldElement51FieldElement51.mul_spec
  check_contract

anodized_contract e04.specs.field.add_assign

theorem fn_pre_implies_post_specs_field_add_assign :
  ∀ (a : field.FieldElement51) (b : field.FieldElement51),
    specs.field.__anodized_fn_requires_add_assign a b = ok true →
    specs.field.add_assign a b ⦃ result =>
      specs.field.__anodized_fn_ensures_add_assign a b result = ok true ⦄ := by
  intro a b h
  obtain ⟨ha_limbs, hb_limbs⟩ :
      field.FieldElement51.LimbsLt 54 a ∧ field.FieldElement51.LimbsLt 54 b := by read_contract h
  unfold specs.field.add_assign
  step with field.FieldElement51.Insts.CoreOpsArithAddAssignSharedAFieldElement51.add_assign_spec
  check_contract

anodized_contract e04.specs.field.sub_assign

theorem fn_pre_implies_post_specs_field_sub_assign :
  ∀ (a : field.FieldElement51) (b : field.FieldElement51),
    specs.field.__anodized_fn_requires_sub_assign a b = ok true →
    specs.field.sub_assign a b ⦃ result =>
      specs.field.__anodized_fn_ensures_sub_assign a b result = ok true ⦄ := by
  intro a b h
  obtain ⟨ha_limbs, hb_limbs⟩ :
      field.FieldElement51.LimbsLt 54 a ∧ field.FieldElement51.LimbsLt 54 b := by read_contract h
  unfold specs.field.sub_assign
  step with field.FieldElement51.Insts.CoreOpsArithSubAssignSharedAFieldElement51.sub_assign_spec
  check_contract

anodized_contract e04.specs.field.mul_assign

theorem fn_pre_implies_post_specs_field_mul_assign :
  ∀ (a : field.FieldElement51) (b : field.FieldElement51),
    specs.field.__anodized_fn_requires_mul_assign a b = ok true →
    specs.field.mul_assign a b ⦃ result =>
      specs.field.__anodized_fn_ensures_mul_assign a b result = ok true ⦄ := by
  intro a b h
  obtain ⟨ha_limbs, hb_limbs⟩ :
      field.FieldElement51.LimbsLt 54 a ∧ field.FieldElement51.LimbsLt 54 b := by read_contract h
  unfold specs.field.mul_assign
  step with field.FieldElement51.Insts.CoreOpsArithMulAssignSharedAFieldElement51.mul_assign_spec
  check_contract

anodized_contract e04.specs.field.neg

theorem fn_pre_implies_post_specs_field_neg :
  ∀ (a : field.FieldElement51),
    specs.field.__anodized_fn_requires_neg a = ok true →
    specs.field.neg a ⦃ result =>
      specs.field.__anodized_fn_ensures_neg a result = ok true ⦄ := by
  intro a h
  have ha_limbs : field.FieldElement51.LimbsLt 54 a := by read_contract h
  unfold specs.field.neg
  step with Shared0FieldElement51.Insts.CoreOpsArithNegFieldElement51.neg_spec
  check_contract

anodized_contract e04.specs.field.negate

theorem fn_pre_implies_post_specs_field_negate :
  ∀ (a : field.FieldElement51),
    specs.field.__anodized_fn_requires_negate a = ok true →
    specs.field.negate a ⦃ result =>
      specs.field.__anodized_fn_ensures_negate a result = ok true ⦄ := by
  intro a h
  have ha_limbs : field.FieldElement51.LimbsLt 54 a := by read_contract h
  unfold specs.field.negate
  step with field.FieldElement51.negate_spec
  check_contract

anodized_contract e04.specs.field.zero

theorem fn_pre_implies_post_specs_field_zero :
  specs.field.__anodized_fn_requires_zero = ok true →
    specs.field.zero ⦃ result =>
      specs.field.__anodized_fn_ensures_zero result = ok true ⦄ := by
  intro _
  unfold specs.field.zero
  step with field.FieldElement51.ZERO_spec
  check_contract

anodized_contract e04.specs.field.one

theorem fn_pre_implies_post_specs_field_one :
  specs.field.__anodized_fn_requires_one = ok true →
    specs.field.one ⦃ result =>
      specs.field.__anodized_fn_ensures_one result = ok true ⦄ := by
  intro _
  unfold specs.field.one
  step with field.FieldElement51.ONE_spec
  check_contract

anodized_contract e04.specs.field.minus_one

theorem fn_pre_implies_post_specs_field_minus_one :
  specs.field.__anodized_fn_requires_minus_one = ok true →
    specs.field.minus_one ⦃ result =>
      specs.field.__anodized_fn_ensures_minus_one result = ok true ⦄ := by
  intro _
  unfold specs.field.minus_one
  step with field.FieldElement51.MINUS_ONE_spec
  check_contract
