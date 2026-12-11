module
public import Arithmetic.Model
public import Arithmetic.FromLimbs
public section

open Aeneas Aeneas.Std Result Aeneas.Std.WP curve25519
open e04.field (FieldElement51)

open e04.field.constant_specs.FieldElement51 (ONE)

namespace e04.field.FieldElement51
@[step]
theorem ONE_spec :
    ONE ⦃ (r : FieldElement51) =>
      r.asNat = 1 ∧ r.LimbsLt 51 ⦄ := by
  unfold ONE
  simp only [field.FieldElement51.asNat_def, Array.asNat_def]
  step*
  subst_vars
  decide
end e04.field.FieldElement51
