module
public import Arithmetic.Model
public import Arithmetic.Helpers.Array
public import Arithmetic.External
public section

open Aeneas Aeneas.Std Result Aeneas.Std.WP curve25519
open e04.field (FieldElement51)

namespace e04.field.FieldElement51.Insts
namespace SubtleConditionallySelectable
@[step]
theorem conditional_swap_spec (a b : FieldElement51) (choice : subtle.Choice)
    (hchoice : choice.IsValid) :
    conditional_swap a b choice ⦃ (a' : FieldElement51) (b' : FieldElement51) =>
      (choice.byte = 0#u8 → a' = a ∧ b' = b) ∧ (choice.byte = 1#u8 → a' = b ∧ b' = a) ⦄ := by
  unfold conditional_swap
  step*
  constructor
  · intro hc
    simp [*, Array.set_getElem_five]
  · intro hc
    simp [*, Array.set_getElem_five]
end e04.field.FieldElement51.Insts.SubtleConditionallySelectable
