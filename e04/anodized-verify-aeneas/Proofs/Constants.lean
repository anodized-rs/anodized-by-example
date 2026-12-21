module
public import Proofs.Contracts
public import Proofs.Scalar.Montgomery
public section

open Aeneas Std Result e04 Anodized

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
set_option exponentiation.threshold 520

theorem fn_pre_implies_post_constants_order : contract constants.order := by
  simp_contract
  unfold constants.L
  simp only [scalar.Scalar52.asNat_def, Array.asNat_def]
  decide

theorem fn_pre_implies_post_constants_lfactor : contract constants.lfactor := by
  intro _
  unfold constants.lfactor constants.LFACTOR
  simp only [Std.WP.spec_ok, eq_ok_iff]
  step*
  all_goals simp_all [curve25519.L_eq_numeral]

theorem fn_pre_implies_post_constants_r : contract constants.r := by
  simp_contract
  unfold constants.R
  simp only [scalar.Scalar52.asNat_def, Array.asNat_def]
  rw [scalar.montgomeryRadix_mod_L]
  decide

theorem fn_pre_implies_post_constants_rr : contract constants.rr := by
  simp_contract
  unfold constants.RR
  simp only [scalar.Scalar52.asNat_def, Array.asNat_def]
  rw [scalar.montgomeryRadix_sq_mod_L]
  decide
