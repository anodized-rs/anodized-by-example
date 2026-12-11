module
public import Arithmetic.Model
public import Arithmetic.Conditional
public import Arithmetic.ConditionalAssign
public import Arithmetic.Neg
public section

/-! # `ConditionallyNegatable::conditional_negate` on field elements -/

open Aeneas Aeneas.Std Result Aeneas.Std.WP curve25519
open e04.field (FieldElement51)

namespace e04.field.FieldElement51

/-- `conditional_negate` on field elements: `x` if `c = 0`, `-x` if `c = 1`; limbs `< 2^54` in,
`< 2^52` out when negated. -/
@[step]
theorem conditional_negate_spec (x : FieldElement51) (c : conditional.Choice)
    (hx : x.LimbsLt 54) :
    conditional.ConditionallyNegatable.Blanket.conditional_negate
      e04.field.FieldElement51.Insts.E04ConditionalConditionallySelectable
      Shared0FieldElement51.Insts.CoreOpsArithNegFieldElement51 x c ⦃ (r : FieldElement51) =>
      (c.flag = false → r = x) ∧
      (c.flag = true → (r.asNat + x.asNat) % curve25519.p = 0 ∧ r.LimbsLt 52) ⦄ := by
  unfold conditional.ConditionallyNegatable.Blanket.conditional_negate
  simp only [Shared0FieldElement51.Insts.CoreOpsArithNegFieldElement51.neg,
    field.FieldElement51.Insts.E04ConditionalConditionallySelectable.conditional_assign]
  step as ⟨n, hn, hnb⟩
  step as ⟨r, hr0, hr1⟩
  exact ⟨hr0, fun hc => by rw [hr1 hc]; exact ⟨hn, hnb⟩⟩

end e04.field.FieldElement51
