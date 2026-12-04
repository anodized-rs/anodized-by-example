module
public import Arithmetic.Model
public import Arithmetic.Scalar.Model
public import Arithmetic.Helpers.Montgomery
public section

open Aeneas Aeneas.Std Result Aeneas.Std.WP
open e04.field (FieldElement51)
open e04.scalar (Scalar52 montgomeryRadix)

namespace e04.constants

theorem RR_spec :
    Scalar52.asNat RR = montgomeryRadix ^ 2 % curve25519.L ∧ RR.LimbsLt 52 := by
  unfold RR
  simp only [scalar.Scalar52.asNat_def, Array.asNat_def]
  rw [scalar.montgomeryRadix_sq_mod_L]
  decide

end e04.constants
