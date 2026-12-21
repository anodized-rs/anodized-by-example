module
public import Proofs.SpecModels
public section

open Aeneas Std Anodized e04

theorem fn_pre_implies_post_field_sixteen_p : contract field.sixteen_p := by
  simp_contract
  unfold field.SIXTEEN_P
  simp only [field.FieldElement51.asNat_def, Array.asNat_def]
  refine ⟨by decide, by decide, ?_⟩
  rw [eq_ok_iff]
  step* <;> simp_all [U64.size_eq]
