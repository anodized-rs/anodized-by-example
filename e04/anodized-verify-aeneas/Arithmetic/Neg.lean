module
public import Arithmetic.Model
public import Arithmetic.Negate
public section

open Aeneas Aeneas.Std Result Aeneas.Std.WP curve25519
open e04.field (FieldElement51)

namespace e04.field
@[step]
theorem neg_spec (self : FieldElement51) (hself : self.LimbsLt 54) :
    neg self ⦃ (r : FieldElement51) =>
      (r.asNat + self.asNat) % curve25519.p = 0 ∧ r.LimbsLt 52 ⦄ := by
  unfold neg
  step*
end e04.field
