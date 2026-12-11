module
public import Arithmetic.Model
public import Arithmetic.SquareLimbs
public section

open Aeneas Aeneas.Std Result Aeneas.Std.WP curve25519
open e04.field (FieldElement51)

namespace e04.field.FieldElement51
@[step]
theorem square_spec (self : FieldElement51) (hself : self.LimbsLt 54) :
    square self ⦃ (r : FieldElement51) =>
      r.asNat % curve25519.p = self.asNat ^ 2 % curve25519.p ∧ r.LimbsLt 52 ⦄ := by
  unfold square
  step*
end e04.field.FieldElement51
