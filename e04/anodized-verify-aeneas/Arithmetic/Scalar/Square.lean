module
public import SpecModels
public import Arithmetic.Model
public import Arithmetic.Scalar.Model
public import Arithmetic.Constants.RR
public import Arithmetic.Helpers.Scalar52
public import Arithmetic.Scalar.MontgomeryReduce
public import Arithmetic.Scalar.MulInternal
public import Arithmetic.Scalar.SquareInternal
public import Arithmetic.Helpers.Montgomery
public section

open Aeneas Aeneas.Std Result Aeneas.Std.WP curve25519
open e04.scalar (Scalar52)

namespace e04.scalar.Scalar52

open Anodized e04

theorem _root_.fn_pre_implies_post_scalar_Scalar52_square (self) :
    contract scalar.Scalar52.square self := by
  intro hpre
  have hself : self.LimbsLt 52 := by read_contract hpre
  have hself' : self.asNat ^ 2 < montgomeryRadix * L := by read_contract hpre
  unfold square
  have_contract hrr := fn_pre_implies_post_constants_rr
  obtain ⟨hRR_lt, hRR⟩ := hrr
  generalize hR2 : montgomeryRadix ^ 2 % L = R2 at hRR
  have hR2L : R2 < L := hR2 ▸ Nat.mod_lt _ L_pos
  have_contract square := fn_pre_implies_post_scalar_Scalar52_square_internal
  step with square self hself as ⟨aa, haa_lt, haa_eq⟩
  rw [← sq] at haa_eq
  have_contract reduce := fn_pre_implies_post_scalar_Scalar52_montgomery_reduce
  step with reduce aa ⟨fun i hi => (haa_lt i hi).trans (by decide),
    haa_eq ▸ hself'⟩ as ⟨t, ht_lt, htL, ht⟩
  have htRR : t.asNat * constants.RR.asNat < montgomeryRadix * L :=
    Nat.mul_lt_mul'' (htL.trans L_lt_montgomeryRadix) (hRR ▸ hR2L)
  have_contract prod := fn_pre_implies_post_scalar_Scalar52_mul_internal
  step with prod t constants.RR ⟨ht_lt, hRR_lt⟩ as ⟨tRR, htRR_lt, htRR_eq⟩
  step with reduce tRR ⟨fun i hi => (htRR_lt i hi).trans (by decide),
    htRR_eq ▸ htRR⟩ as ⟨r, hr_lt, hrL, hr⟩
  rw [htRR_eq, hRR, ← hR2] at hr
  have h := mod_L_of_mul_montgomeryRadix_eq_mul_RR hr
  rw [Nat.mod_eq_of_lt hrL] at h
  rw [ht, haa_eq] at h
  clear * - h hr_lt
  check_contract

end e04.scalar.Scalar52
