module
public import Arithmetic.Model
public import Arithmetic.Scalar.Model
public import Arithmetic.Helpers.Montgomery
public section

open Aeneas Aeneas.Std Result Aeneas.Std.WP
open e04.field (FieldElement51)
open e04.scalar (Scalar52 montgomeryRadix)

namespace e04.constants

theorem R_spec :
    Scalar52.asNat R = montgomeryRadix % curve25519.L ∧ R.LimbsLt 52 := by
  unfold R
  simp only [scalar.Scalar52.asNat_def, Array.asNat_def]
  rw [scalar.montgomeryRadix_mod_L]
  decide

end e04.constants
