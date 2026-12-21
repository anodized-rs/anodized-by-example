module
public import Proofs.SpecModels
public import Proofs.Model
public import Proofs.Scalar.Model
public import Proofs.Helpers.Montgomery
public section

open Aeneas Std Anodized e04

theorem fn_pre_implies_post_constants_r : contract constants.r := by
  simp_contract
  unfold constants.R
  simp only [scalar.Scalar52.asNat_def, Array.asNat_def]
  rw [scalar.montgomeryRadix_mod_L]
  decide
