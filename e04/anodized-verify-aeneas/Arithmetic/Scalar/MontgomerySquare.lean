module
public import SpecModels
public import Arithmetic.Model
public import Arithmetic.Scalar.Model
public import Arithmetic.Scalar.MontgomeryReduce
public import Arithmetic.Scalar.SquareInternal
public section

open Aeneas Aeneas.Std Result Aeneas.Std.WP curve25519
open e04.scalar (Scalar52)

namespace e04.scalar.Scalar52

open Anodized e04

theorem _root_.fn_pre_implies_post_scalar_Scalar52_montgomery_square (self) :
    contract scalar.Scalar52.montgomery_square self := by
  intro hpre
  have hself : self.LimbsLt 52 := by read_contract hpre
  have hself' : self.asNat ^ 2 < montgomeryRadix * L := by read_contract hpre
  unfold montgomery_square
  step with square_internal_spec self hself as ⟨aa, haa_eq, haa_lt⟩
  step with montgomery_reduce_spec aa (fun i hi => (haa_lt i hi).trans (by decide))
    (haa_eq ▸ hself') as ⟨r, hr, hrL, hr_lt⟩
  rw [haa_eq] at hr
  clear * - hr hrL hr_lt
  check_contract

end e04.scalar.Scalar52
