module
public import Arithmetic.Model
public import Arithmetic.Scalar.Model
public import Arithmetic.Scalar.MontgomeryReduce
public import Arithmetic.Scalar.MulInternal
public section

open Aeneas Aeneas.Std Result Aeneas.Std.WP curve25519
open e04.scalar (Scalar52)

namespace e04.scalar.Scalar52

@[step]
theorem montgomery_mul_spec (a b : Scalar52) (ha : a.LimbsLt 52)
    (hb : b.LimbsLt 52) (hab : a.asNat * b.asNat < montgomeryRadix * L) :
    montgomery_mul a b ⦃ (r : Scalar52) =>
      r.asNat * montgomeryRadix % L = a.asNat * b.asNat % L ∧ r.asNat < L ∧
      r.LimbsLt 52 ⦄ := by
  unfold montgomery_mul
  step with mul_internal_spec a b ha hb as ⟨ab, hab_eq, hab_lt⟩
  step with montgomery_reduce_spec ab (fun i hi => (hab_lt i hi).trans (by decide))
    (hab_eq ▸ hab) as ⟨r, hr, hrL, hr_lt⟩
  exact ⟨hab_eq ▸ hr, hrL, hr_lt⟩

end e04.scalar.Scalar52
