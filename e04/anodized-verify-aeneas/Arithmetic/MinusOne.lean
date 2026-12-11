module
public import Arithmetic.Model
public import Arithmetic.FromLimbs
public section

open Aeneas Aeneas.Std Result Aeneas.Std.WP curve25519
open e04.field (FieldElement51)

open e04.field.constant_specs.FieldElement51 (MINUS_ONE)

namespace e04.field.FieldElement51
@[step]
theorem MINUS_ONE_spec :
    MINUS_ONE ⦃ (r : FieldElement51) =>
      r.asNat + 1 = p ∧ r.LimbsLt 51 ⦄ := by
  unfold MINUS_ONE
  simp only [field.FieldElement51.asNat_def, Array.asNat_def]
  step*
  subst_vars
  refine ⟨?_, by decide⟩
  apply Nat.add_right_cancel (m := 19)
  rw [p_add_nineteen]
  decide
end e04.field.FieldElement51
