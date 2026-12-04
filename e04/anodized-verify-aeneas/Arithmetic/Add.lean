module
public import Arithmetic.Model
public import Arithmetic.AddAssign
public section

open Aeneas Aeneas.Std Result Aeneas.Std.WP curve25519
open e04.field (FieldElement51)

namespace e04.Shared0FieldElement51.Insts
namespace CoreOpsArithAddSharedAFieldElement51FieldElement51
@[step]
theorem add_spec (self rhs : FieldElement51)
    (hself : self.LimbsLt 54) (hrhs : rhs.LimbsLt 54) :
    add self rhs ⦃ (r : FieldElement51) =>
      ∀ i : ℕ, i < 5 → r[i]!.val = self[i]!.val + rhs[i]!.val ⦄ := by
  unfold add
  step*
end e04.Shared0FieldElement51.Insts.CoreOpsArithAddSharedAFieldElement51FieldElement51
