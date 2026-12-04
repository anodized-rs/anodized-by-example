import Contracts.Common
import Arithmetic.Scalar.Square
import Arithmetic.Scalar.Mul
import Arithmetic.Scalar.AsMontgomery
import Arithmetic.Scalar.FromMontgomery
import Arithmetic.Scalar.MontgomerySquare
import Arithmetic.Scalar.FromBytes
import Arithmetic.Scalar.FromBytesWide
import Arithmetic.Scalar.ToBytes

open Aeneas Std Result e04
open curve25519 (L)
open e04.scalar (montgomeryRadix)

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
set_option exponentiation.threshold 520
attribute [local step_simps] e04.anodized.__.eval e04.anodized.__.eval_once e04.anodized.__.apply_keep

anodized_contract e04.scalar.Scalar52.from_bytes

theorem fn_pre_implies_post_scalar_Scalar52_from_bytes :
  ∀ (bytes : Aeneas.Std.Array Std.U8 32#usize),
    scalar.Scalar52.__anodized_fn_requires_from_bytes bytes = ok true →
    scalar.Scalar52.from_bytes bytes ⦃ result =>
      scalar.Scalar52.__anodized_fn_ensures_from_bytes bytes result = ok true ⦄ := by
  intro bytes _
  step with scalar.Scalar52.from_bytes_spec
  check_contract

anodized_contract e04.scalar.Scalar52.from_bytes_wide

theorem fn_pre_implies_post_scalar_Scalar52_from_bytes_wide :
  ∀ (bytes : Aeneas.Std.Array Std.U8 64#usize),
    scalar.Scalar52.__anodized_fn_requires_from_bytes_wide bytes = ok true →
    scalar.Scalar52.from_bytes_wide bytes ⦃ result =>
      scalar.Scalar52.__anodized_fn_ensures_from_bytes_wide bytes result = ok true ⦄ := by
  intro bytes _
  step with scalar.Scalar52.from_bytes_wide_spec
  check_contract

anodized_contract e04.scalar.Scalar52.to_bytes

theorem fn_pre_implies_post_scalar_Scalar52_to_bytes :
  ∀ (self : scalar.Scalar52),
    scalar.Scalar52.__anodized_fn_requires_to_bytes self = ok true →
    scalar.Scalar52.to_bytes self ⦃ result =>
      scalar.Scalar52.__anodized_fn_ensures_to_bytes self result = ok true ⦄ := by
  intro self h
  obtain ⟨hself_limbs, hself_value⟩ : self.LimbsLt 52 ∧ self.asNat < 2 ^ 256 := by read_contract h
  step with scalar.Scalar52.to_bytes_spec
  check_contract

anodized_contract e04.scalar.Scalar52.add

theorem fn_pre_implies_post_scalar_Scalar52_add :
  ∀ (a : scalar.Scalar52) (b : scalar.Scalar52),
    scalar.Scalar52.__anodized_fn_requires_add a b = ok true →
    scalar.Scalar52.add a b ⦃ result =>
      scalar.Scalar52.__anodized_fn_ensures_add a b result = ok true ⦄ := by
  intro a b h
  obtain ⟨ha_limbs, hb_limbs, ha_value, hb_value⟩ : a.LimbsLt 52 ∧ b.LimbsLt 52 ∧ a.asNat < L ∧ b.asNat < L := by read_contract h
  step with scalar.Scalar52.add_spec
  check_contract

anodized_contract e04.scalar.Scalar52.sub

theorem fn_pre_implies_post_scalar_Scalar52_sub :
  ∀ (a : scalar.Scalar52) (b : scalar.Scalar52),
    scalar.Scalar52.__anodized_fn_requires_sub a b = ok true →
    scalar.Scalar52.sub a b ⦃ result =>
      scalar.Scalar52.__anodized_fn_ensures_sub a b result = ok true ⦄ := by
  intro a b h
  obtain ⟨ha_limbs, hb_limbs, ha_value, hb_value⟩ :
      a.LimbsLt 52 ∧ b.LimbsLt 52 ∧ a.asNat < b.asNat + L ∧ b.asNat ≤ L := by read_contract h
  step with scalar.Scalar52.sub_spec
  check_contract

anodized_contract e04.scalar.Scalar52.mul_internal

theorem fn_pre_implies_post_scalar_Scalar52_mul_internal :
  ∀ (a : scalar.Scalar52) (b : scalar.Scalar52),
    scalar.Scalar52.__anodized_fn_requires_mul_internal a b = ok true →
    scalar.Scalar52.mul_internal a b ⦃ result =>
      scalar.Scalar52.__anodized_fn_ensures_mul_internal a b result = ok true ⦄ := by
  intro a b h
  obtain ⟨ha_limbs, hb_limbs⟩ : a.LimbsLt 52 ∧ b.LimbsLt 52 := by read_contract h
  step with scalar.Scalar52.mul_internal_spec
  check_contract

anodized_contract e04.scalar.Scalar52.square_internal

theorem fn_pre_implies_post_scalar_Scalar52_square_internal :
  ∀ (a : scalar.Scalar52),
    scalar.Scalar52.__anodized_fn_requires_square_internal a = ok true →
    scalar.Scalar52.square_internal a ⦃ result =>
      scalar.Scalar52.__anodized_fn_ensures_square_internal a result = ok true ⦄ := by
  intro a h
  have ha_limbs : a.LimbsLt 52 := by read_contract h
  step with scalar.Scalar52.square_internal_spec
  check_contract

anodized_contract e04.scalar.Scalar52.montgomery_reduce

theorem fn_pre_implies_post_scalar_Scalar52_montgomery_reduce :
  ∀ (limbs : Aeneas.Std.Array Std.U128 9#usize),
    scalar.Scalar52.__anodized_fn_requires_montgomery_reduce limbs = ok true →
    scalar.Scalar52.montgomery_reduce limbs ⦃ result =>
      scalar.Scalar52.__anodized_fn_ensures_montgomery_reduce limbs result = ok true ⦄ := by
  intro limbs h
  obtain ⟨hlimbs, hvalue⟩ :
      (∀ i < 9, limbs[i]!.val < 2 ^ 127) ∧ limbs.asNat 52 < montgomeryRadix * L := by read_contract h
  step with scalar.Scalar52.montgomery_reduce_spec
  check_contract

anodized_contract e04.scalar.Scalar52.mul

theorem fn_pre_implies_post_scalar_Scalar52_mul :
  ∀ (a : scalar.Scalar52) (b : scalar.Scalar52),
    scalar.Scalar52.__anodized_fn_requires_mul a b = ok true →
    scalar.Scalar52.mul a b ⦃ result =>
      scalar.Scalar52.__anodized_fn_ensures_mul a b result = ok true ⦄ := by
  intro a b h
  obtain ⟨ha_limbs, hb_limbs, hproduct⟩ :
      a.LimbsLt 52 ∧ b.LimbsLt 52 ∧ a.asNat * b.asNat < montgomeryRadix * L := by read_contract h
  step with scalar.Scalar52.mul_spec
  check_contract

anodized_contract e04.scalar.Scalar52.montgomery_mul

theorem fn_pre_implies_post_scalar_Scalar52_montgomery_mul :
  ∀ (a : scalar.Scalar52) (b : scalar.Scalar52),
    scalar.Scalar52.__anodized_fn_requires_montgomery_mul a b = ok true →
    scalar.Scalar52.montgomery_mul a b ⦃ result =>
      scalar.Scalar52.__anodized_fn_ensures_montgomery_mul a b result = ok true ⦄ := by
  intro a b h
  obtain ⟨ha_limbs, hb_limbs, hproduct⟩ :
      a.LimbsLt 52 ∧ b.LimbsLt 52 ∧ a.asNat * b.asNat < montgomeryRadix * L := by read_contract h
  step with scalar.Scalar52.montgomery_mul_spec
  check_contract

anodized_contract e04.scalar.Scalar52.square

theorem fn_pre_implies_post_scalar_Scalar52_square :
  ∀ (self : scalar.Scalar52),
    scalar.Scalar52.__anodized_fn_requires_square self = ok true →
    scalar.Scalar52.square self ⦃ result =>
      scalar.Scalar52.__anodized_fn_ensures_square self result = ok true ⦄ := by
  intro self h
  obtain ⟨hself_limbs, hproduct⟩ : self.LimbsLt 52 ∧ self.asNat ^ 2 < montgomeryRadix * L := by read_contract h
  step with scalar.Scalar52.square_spec
  check_contract

anodized_contract e04.scalar.Scalar52.montgomery_square

theorem fn_pre_implies_post_scalar_Scalar52_montgomery_square :
  ∀ (self : scalar.Scalar52),
    scalar.Scalar52.__anodized_fn_requires_montgomery_square self = ok true →
    scalar.Scalar52.montgomery_square self ⦃ result =>
      scalar.Scalar52.__anodized_fn_ensures_montgomery_square self result = ok true ⦄ := by
  intro self h
  obtain ⟨hself_limbs, hproduct⟩ : self.LimbsLt 52 ∧ self.asNat ^ 2 < montgomeryRadix * L := by read_contract h
  step with scalar.Scalar52.montgomery_square_spec
  check_contract

anodized_contract e04.scalar.Scalar52.as_montgomery

theorem fn_pre_implies_post_scalar_Scalar52_as_montgomery :
  ∀ (self : scalar.Scalar52),
    scalar.Scalar52.__anodized_fn_requires_as_montgomery self = ok true →
    scalar.Scalar52.as_montgomery self ⦃ result =>
      scalar.Scalar52.__anodized_fn_ensures_as_montgomery self result = ok true ⦄ := by
  intro self h
  have hself_limbs : self.LimbsLt 52 := by read_contract h
  step with scalar.Scalar52.as_montgomery_spec
  check_contract

anodized_contract e04.scalar.Scalar52.from_montgomery

theorem fn_pre_implies_post_scalar_Scalar52_from_montgomery :
  ∀ (self : scalar.Scalar52),
    scalar.Scalar52.__anodized_fn_requires_from_montgomery self = ok true →
    scalar.Scalar52.from_montgomery self ⦃ result =>
      scalar.Scalar52.__anodized_fn_ensures_from_montgomery self result = ok true ⦄ := by
  intro self h
  have hself_limbs : self.LimbsLt 52 := by read_contract h
  step with scalar.Scalar52.from_montgomery_spec
  check_contract

anodized_contract e04.scalar.Scalar52.montgomery_reduce.part1

theorem fn_pre_implies_post_scalar_Scalar52_montgomery_reduce_part1 :
  ∀ (sum : Std.U128),
    scalar.Scalar52.montgomery_reduce.__anodized_fn_requires_part1 sum = ok true →
    scalar.Scalar52.montgomery_reduce.part1 sum ⦃ result =>
      scalar.Scalar52.montgomery_reduce.__anodized_fn_ensures_part1 sum result = ok true ⦄ := by
  intro sum h
  have hsum : sum.val + 2 ^ 104 ≤ 2 ^ 128 := by read_contract h
  step with scalar.Scalar52.montgomery_reduce.part1_spec as ⟨result, hcarry, hword⟩
  obtain ⟨carry, word⟩ := result
  check_contract

anodized_contract e04.scalar.Scalar52.montgomery_reduce.part2

theorem fn_pre_implies_post_scalar_Scalar52_montgomery_reduce_part2 :
  ∀ (sum : Std.U128),
    scalar.Scalar52.montgomery_reduce.__anodized_fn_requires_part2 sum = ok true →
    scalar.Scalar52.montgomery_reduce.part2 sum ⦃ result =>
      scalar.Scalar52.montgomery_reduce.__anodized_fn_ensures_part2 sum result = ok true ⦄ := by
  intro sum _
  step with scalar.Scalar52.montgomery_reduce.part2_spec as ⟨result, hcarry, hword⟩
  obtain ⟨carry, word⟩ := result
  check_contract
