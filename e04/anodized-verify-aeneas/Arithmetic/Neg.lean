module
public import Arithmetic.Model
public import Arithmetic.Negate
public section

open Aeneas Aeneas.Std Result Aeneas.Std.WP curve25519
open e04.field (FieldElement51)

namespace e04.Shared0FieldElement51.Insts.CoreOpsArithNegFieldElement51
@[step]
theorem neg_spec (self : FieldElement51) (hself : self.LimbsLt 54) :
    neg self ⦃ (r : FieldElement51) =>
      (r.asNat + self.asNat) % p = 0 ∧ r.LimbsLt 52 ⦄ := by
  unfold neg
  step*
end e04.Shared0FieldElement51.Insts.CoreOpsArithNegFieldElement51
