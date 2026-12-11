module
public import Arithmetic.Model
public import Arithmetic.Sub
public section

open Aeneas Aeneas.Std Result Aeneas.Std.WP curve25519
open e04.field (FieldElement51)

namespace e04.field
@[step]
theorem sub_assign_spec (self rhs : FieldElement51)
    (hself : self.LimbsLt 54) (hrhs : rhs.LimbsLt 54) :
    sub_assign self rhs ⦃ (r : FieldElement51) =>
      (r.asNat + rhs.asNat) % curve25519.p = self.asNat % curve25519.p ∧ r.LimbsLt 52 ⦄ := by
  unfold sub_assign
  step*
end e04.field
