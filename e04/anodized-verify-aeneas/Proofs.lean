import Arithmetic
import Contracts.Field
import Contracts.Scalar
import Contracts.Adapters

open Aeneas Std Result
open e04

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

attribute [local step_simps] e04.anodized.__.eval e04.anodized.__.eval_once
  e04.anodized.__.apply_keep
anodized_contract e04.field.FieldElement51.reduce

theorem fn_pre_implies_post_field_FieldElement51_reduce :
  ∀ (limbs : Aeneas.Std.Array Std.U64 5#usize),
    field.FieldElement51.__anodized_fn_requires_reduce limbs = ok true →
    field.FieldElement51.reduce limbs ⦃ result =>
      field.FieldElement51.__anodized_fn_ensures_reduce limbs result = ok true ⦄ := by
  intro limbs _
  step with field.FieldElement51.reduce_spec as ⟨r, hrmod, hrbound, hrlt⟩
  rw [eq_ok_iff]
  step*
  simp_all [limbValue_asNat, field.FieldElement51.asNat_def]
  have hpI : (57896044618658097711785492504343953926634992332820282019728792003956564819949 : Int)
      = (curve25519.p : Int) := by norm_num [curve25519.p_eq_numeral]
  rw [hpI, ← Int.ofNat_tmod, ← Int.ofNat_tmod]
  refine ⟨by exact_mod_cast hrmod, ?_, ?_⟩
  · intro i hi
    have hb := hrbound i hi
    norm_num at hb
    have hir : i < r.val.length := by simpa using hi
    simpa only [Array.getElem!_Nat_eq, List.getElem!_eq_getElem?_getD,
      List.getElem?_eq_getElem hir, Option.getD_some] using hb
  · simpa only [curve25519.p_eq_numeral] using hrlt

anodized_contract e04.field.MulShared0FieldElement51SharedAFieldElement51FieldElement51.mul.m

theorem fn_pre_implies_post_field_MulShared0FieldElement51SharedAFieldElement51FieldElement51_mul_m :
  ∀ (x : Std.U64) (y : Std.U64),
    field.MulShared0FieldElement51SharedAFieldElement51FieldElement51.mul.__anodized_fn_requires_m x y = ok true →
    field.MulShared0FieldElement51SharedAFieldElement51FieldElement51.mul.m x y ⦃ result =>
      field.MulShared0FieldElement51SharedAFieldElement51FieldElement51.mul.__anodized_fn_ensures_m x y result = ok true ⦄ := by
  intro x y _
  step with field.MulShared0FieldElement51SharedAFieldElement51FieldElement51.mul.m_spec
  rw [eq_ok_iff]
  step*

anodized_contract e04.field.FieldElement51.to_bytes

theorem fn_pre_implies_post_field_FieldElement51_to_bytes :
  ∀ (self : field.FieldElement51),
    field.FieldElement51.__anodized_fn_requires_to_bytes self = ok true →
    field.FieldElement51.to_bytes self ⦃ result =>
      field.FieldElement51.__anodized_fn_ensures_to_bytes self result = ok true ⦄ := by
  intro self _
  step with field.FieldElement51.to_bytes_spec as ⟨r, hr⟩
  rw [eq_ok_iff]
  step*
  simp_all [limbValue_asNat, field.FieldElement51.asNat_def]
  have hbytes : byteValue r.val 32 = (Array.asNat 8 r : Int) := by
    simpa using byteValue_asNat r
  rw [hbytes]
  have hpI : (57896044618658097711785492504343953926634992332820282019728792003956564819949 : Int)
      = (curve25519.p : Int) := by norm_num [curve25519.p_eq_numeral]
  rw [hpI, ← Int.ofNat_tmod]
  exact_mod_cast hr

theorem fn_pre_implies_post_field_square_limbs_m :
  ∀ (x : Std.U64) (y : Std.U64),
    field.square_limbs.__anodized_fn_requires_m x y = ok true →
    field.square_limbs.m x y ⦃ result =>
      field.square_limbs.__anodized_fn_ensures_m x y result = ok true ⦄ :=
  fn_pre_implies_post_field_MulShared0FieldElement51SharedAFieldElement51FieldElement51_mul_m

theorem fn_pre_implies_post_scalar_m :
  ∀ (x : Std.U64) (y : Std.U64),
    scalar.__anodized_fn_requires_m x y = ok true →
    scalar.m x y ⦃ result =>
      scalar.__anodized_fn_ensures_m x y result = ok true ⦄ :=
  fn_pre_implies_post_field_MulShared0FieldElement51SharedAFieldElement51FieldElement51_mul_m
