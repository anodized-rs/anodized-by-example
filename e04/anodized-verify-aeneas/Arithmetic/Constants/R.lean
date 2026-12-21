module
public import SpecModels
public import Arithmetic.Model
public import Arithmetic.Scalar.Model
public import Arithmetic.Helpers.Montgomery
public section

open Aeneas Std Anodized e04

theorem fn_pre_implies_post_constants_r : contract constants.r := by
  simp_contract
  unfold constants.R
  simp only [scalar.Scalar52.asNat_def, Array.asNat_def]
  rw [scalar.montgomeryRadix_mod_L]
  decide
