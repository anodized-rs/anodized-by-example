module
public import Proofs.Contracts
public section

open Aeneas Std Result e04 Anodized

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
set_option exponentiation.threshold 520

theorem fn_pre_implies_post_field_sixteen_p : contract field.sixteen_p := by
  simp_contract
  unfold field.SIXTEEN_P
  simp only [field.FieldElement51.asNat_def, Array.asNat_def]
  refine ⟨by decide, by decide, ?_⟩
  rw [eq_ok_iff]
  step* <;> simp_all [U64.size_eq]

local macro "check_field_constant " f:ident c:ident : tactic => `(tactic|(
  intro _
  unfold $f $c field.FieldElement51.from_limbs
  simp only [Std.WP.spec_ok, eq_ok_iff]
  step as ⟨bound, hb⟩
  have hvalid : bound = true := by rw [hb]; decide
  rw [ite_eq_left hvalid]
  step*
  simp_all [limbValue]
  decide))

theorem fn_pre_implies_post_field_zero : contract field.zero := by
  check_field_constant field.zero field.FieldElement51.ZERO

theorem fn_pre_implies_post_field_one : contract field.one := by
  check_field_constant field.one field.FieldElement51.ONE

theorem fn_pre_implies_post_field_minus_one : contract field.minus_one := by
  check_field_constant field.minus_one field.FieldElement51.MINUS_ONE
