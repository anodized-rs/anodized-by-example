module
public import Arithmetic.Model
public import Arithmetic.FromLimbs
public section

open Aeneas Aeneas.Std Result Aeneas.Std.WP curve25519
open e04.field (FieldElement51)

namespace e04.field.FieldElement51
@[step]
theorem ZERO_spec :
    ZERO ⦃ (r : FieldElement51) =>
      r.asNat = 0 ∧ r.LimbsLt 51 ⦄ := by
  unfold ZERO
  simp only [field.FieldElement51.asNat_def, Array.asNat_def]
  step*
  subst_vars
  decide
end e04.field.FieldElement51
