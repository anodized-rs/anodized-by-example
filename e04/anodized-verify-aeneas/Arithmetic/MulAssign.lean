module
public import Arithmetic.Model
public import Arithmetic.Mul
public section

open Aeneas Aeneas.Std Result Aeneas.Std.WP curve25519
open e04.field (FieldElement51)

namespace e04.field.FieldElement51.Insts
namespace CoreOpsArithMulAssignSharedAFieldElement51
@[step]
theorem mul_assign_spec (self rhs : FieldElement51)
    (hself : self.LimbsLt 54) (hrhs : rhs.LimbsLt 54) :
    mul_assign self rhs ⦃ (r : FieldElement51) =>
      r.asNat % p = self.asNat * rhs.asNat % p ∧ r.LimbsLt 52 ⦄ := by
  unfold mul_assign
  step*
end CoreOpsArithMulAssignSharedAFieldElement51
end e04.field.FieldElement51.Insts
