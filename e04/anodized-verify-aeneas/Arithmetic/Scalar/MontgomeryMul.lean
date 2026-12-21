module
public import SpecModels
public import Arithmetic.Model
public import Arithmetic.Scalar.Model
public import Arithmetic.Scalar.MontgomeryReduce
public import Arithmetic.Scalar.MulInternal
public section

open Aeneas Aeneas.Std Result Aeneas.Std.WP curve25519
open e04.scalar (Scalar52)

namespace e04.scalar.Scalar52

open Anodized e04

theorem _root_.fn_pre_implies_post_scalar_Scalar52_montgomery_mul (a b) :
    contract scalar.Scalar52.montgomery_mul a b := by
  simp_contract
  rintro ⟨ha, hb, hab⟩
  unfold montgomery_mul
  have_contract prod := fn_pre_implies_post_scalar_Scalar52_mul_internal
  step with prod a b ⟨ha, hb⟩ as ⟨ab, hab_lt, hab_eq⟩
  have_contract reduce := fn_pre_implies_post_scalar_Scalar52_montgomery_reduce
  step with reduce ab ⟨fun i hi => (hab_lt i hi).trans (by decide),
    hab_eq ▸ hab⟩ as ⟨r, hr_lt, hrL, hr⟩
  exact ⟨hr_lt, hrL, hab_eq ▸ hr⟩

end e04.scalar.Scalar52
