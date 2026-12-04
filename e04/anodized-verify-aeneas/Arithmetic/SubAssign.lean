module
public import Arithmetic.Model
public import Arithmetic.Sub
public section

open Aeneas Aeneas.Std Result Aeneas.Std.WP curve25519
open e04.field (FieldElement51)

namespace e04.field.FieldElement51.Insts
namespace CoreOpsArithSubAssignSharedAFieldElement51
@[step]
theorem sub_assign_spec (self rhs : FieldElement51)
    (hself : self.LimbsLt 54) (hrhs : rhs.LimbsLt 54) :
    sub_assign self rhs ⦃ (r : FieldElement51) =>
      (r.asNat + rhs.asNat) % p = self.asNat % p ∧ r.LimbsLt 52 ⦄ := by
  unfold sub_assign
  step*
end CoreOpsArithSubAssignSharedAFieldElement51
end e04.field.FieldElement51.Insts
