import Arithmetic
import SpecModels

open Aeneas Std Result
open e04

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

attribute [local step_simps] e04.anodized.__.eval e04.anodized.__.eval_once
  e04.anodized.__.apply_keep
attribute [local step_simps]
  e04.field.FieldElement51.__anodized_fn_ensures_reduce.closure_4.closure.Insts.CoreOpsFunctionFnTupleBool.call
  e04.field.FieldElement51.__anodized_fn_ensures_reduce.closure_4.closure.Insts.CoreOpsFunctionFnOnceTupleBool.call_once
  e04.field.FieldElement51.__anodized_fn_ensures_reduce.closure_4.Insts.CoreOpsFunctionFnTupleFieldElement51PairBoolFieldElement51.call
  e04.field.FieldElement51.__anodized_fn_ensures_reduce.closure_4.Insts.CoreOpsFunctionFnOnceTupleFieldElement51PairBoolFieldElement51.call_once
  e04.field.FieldElement51.__anodized_fn_ensures_reduce.closure_3.closure.Insts.CoreOpsFunctionFnTupleBool.call
  e04.field.FieldElement51.__anodized_fn_ensures_reduce.closure_3.closure.Insts.CoreOpsFunctionFnOnceTupleBool.call_once
  e04.field.FieldElement51.__anodized_fn_ensures_reduce.closure_3.Insts.CoreOpsFunctionFnTupleFieldElement51PairBoolFieldElement51.call
  e04.field.FieldElement51.__anodized_fn_ensures_reduce.closure_3.Insts.CoreOpsFunctionFnOnceTupleFieldElement51PairBoolFieldElement51.call_once
  e04.field.FieldElement51.__anodized_fn_ensures_reduce.closure_2.closure.Insts.CoreOpsFunctionFnTupleBool.call
  e04.field.FieldElement51.__anodized_fn_ensures_reduce.closure_2.closure.Insts.CoreOpsFunctionFnOnceTupleBool.call_once
  e04.field.FieldElement51.__anodized_fn_ensures_reduce.closure_2.Insts.CoreOpsFunctionFnTupleFieldElement51PairBoolFieldElement51.call
  e04.field.FieldElement51.__anodized_fn_ensures_reduce.closure_2.Insts.CoreOpsFunctionFnOnceTupleFieldElement51PairBoolFieldElement51.call_once
  e04.field.FieldElement51.__anodized_fn_ensures_reduce.closure_1.Insts.CoreOpsFunctionFnOnceTupleFieldElement51.call_once
  e04.field.FieldElement51.__anodized_fn_ensures_reduce.closure.Insts.CoreOpsFunctionFnTupleArrayU645.call
  e04.field.FieldElement51.__anodized_fn_ensures_reduce.closure.Insts.CoreOpsFunctionFnOnceTupleArrayU645.call_once
  e04.field.FieldElement51.__anodized_fn_ensures_reduce

theorem eq_ok_iff {α} {m : Result α} {v : α} :
    m = ok v ↔ Std.WP.spec m (fun x => x = v) := by
  cases m <;> simp

theorem limbValue_asNat (a : Std.Array Std.U64 5#usize) (bits : Nat) :
    limbValue a.val bits 5 = (a.asNat bits : Int) := by
  simp [limbValue, Array.asNat_eq_sum, Array.getElem!_Nat_eq]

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

attribute [local step_simps]
  e04.field.MulShared0FieldElement51SharedAFieldElement51FieldElement51.mul.__anodized_fn_ensures_m.closure_1.closure.Insts.CoreOpsFunctionFnTupleBool.call
  e04.field.MulShared0FieldElement51SharedAFieldElement51FieldElement51.mul.__anodized_fn_ensures_m.closure_1.closure.Insts.CoreOpsFunctionFnOnceTupleBool.call_once
  e04.field.MulShared0FieldElement51SharedAFieldElement51FieldElement51.mul.__anodized_fn_ensures_m.closure_1.Insts.CoreOpsFunctionFnTupleU128PairBoolU128.call
  e04.field.MulShared0FieldElement51SharedAFieldElement51FieldElement51.mul.__anodized_fn_ensures_m.closure_1.Insts.CoreOpsFunctionFnOnceTupleU128PairBoolU128.call_once
  e04.field.MulShared0FieldElement51SharedAFieldElement51FieldElement51.mul.__anodized_fn_ensures_m.closure.Insts.CoreOpsFunctionFnOnceTupleU128.call_once
  e04.field.MulShared0FieldElement51SharedAFieldElement51FieldElement51.mul.__anodized_fn_ensures_m

theorem fn_pre_implies_post_field_MulShared0FieldElement51SharedAFieldElement51FieldElement51_mul_m :
  ∀ (x : Std.U64) (y : Std.U64),
    field.MulShared0FieldElement51SharedAFieldElement51FieldElement51.mul.__anodized_fn_requires_m x y = ok true →
    field.MulShared0FieldElement51SharedAFieldElement51FieldElement51.mul.m x y ⦃ result =>
      field.MulShared0FieldElement51SharedAFieldElement51FieldElement51.mul.__anodized_fn_ensures_m x y result = ok true ⦄ := by
  intro x y _
  step with field.MulShared0FieldElement51SharedAFieldElement51FieldElement51.mul.m_spec
  rw [eq_ok_iff]
  step*

theorem byteValue_asNat {n : Std.Usize} (a : Std.Array Std.U8 n) :
    byteValue a.val n.val = (a.asNat 8 : Int) := by
  simp [byteValue, Array.asNat_eq_sum, Array.getElem!_Nat_eq]

attribute [local step_simps]
  e04.field.FieldElement51.__anodized_fn_ensures_to_bytes.closure.Insts.CoreOpsFunctionFnOnceTupleArrayU832.call_once
  e04.field.FieldElement51.__anodized_fn_ensures_to_bytes.closure_1.closure.Insts.CoreOpsFunctionFnTupleBool.call
  e04.field.FieldElement51.__anodized_fn_ensures_to_bytes.closure_1.closure.Insts.CoreOpsFunctionFnOnceTupleBool.call_once
  e04.field.FieldElement51.__anodized_fn_ensures_to_bytes.closure_1.Insts.CoreOpsFunctionFnTupleArrayU832PairBoolArrayU832.call
  e04.field.FieldElement51.__anodized_fn_ensures_to_bytes.closure_1.Insts.CoreOpsFunctionFnOnceTupleArrayU832PairBoolArrayU832.call_once
  e04.field.FieldElement51.__anodized_fn_ensures_to_bytes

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
