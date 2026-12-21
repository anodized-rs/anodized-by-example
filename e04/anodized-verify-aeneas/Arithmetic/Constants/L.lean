module
public import SpecModels
public import Arithmetic.Model
public import Arithmetic.Scalar.Model
public import Arithmetic.Helpers.Radix
public section

open Aeneas Std Anodized e04

theorem fn_pre_implies_post_constants_order : contract constants.order := by
  simp_contract
  unfold constants.L
  simp only [scalar.Scalar52.asNat_def, Array.asNat_def]
  decide
