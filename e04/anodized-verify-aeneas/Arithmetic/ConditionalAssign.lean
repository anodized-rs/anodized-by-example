module
public import Arithmetic.Model
public import Arithmetic.Helpers.Array
public import Arithmetic.Conditional
public section

open Aeneas Aeneas.Std Result Aeneas.Std.WP curve25519
open e04.field (FieldElement51)

namespace e04.field
@[step]
theorem conditional_assign_spec (self other : FieldElement51) (choice : conditional.Choice) :
    conditional_assign self other choice ⦃ (r : FieldElement51) =>
      (choice.flag = false → r = self) ∧ (choice.flag = true → r = other) ⦄ := by
  unfold conditional_assign
  step*
  constructor
  · intro hc
    simp [*, Array.set_getElem_five]
  · intro hc
    simp [*, Array.set_getElem_five]
end e04.field
