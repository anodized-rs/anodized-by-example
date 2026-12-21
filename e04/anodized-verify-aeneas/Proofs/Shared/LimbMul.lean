module
public import Proofs.Contracts
public section

open Aeneas Std Result e04 Anodized

theorem fn_pre_implies_post_field_mul_m (x y) :
    contract field.mul.m x y := by
  intro _
  unfold field.mul.m
  step*
  check_contract

theorem fn_pre_implies_post_field_square_limbs_m (x y) : contract field.square_limbs.m x y :=
  fn_pre_implies_post_field_mul_m x y

theorem fn_pre_implies_post_scalar_m (x y) : contract scalar.m x y :=
  fn_pre_implies_post_field_mul_m x y

namespace e04.scalar

/-- `m` on a 53-bit and a 52-bit factor, with the bound on the product (for the limb products,
activated with `open scoped Helpers.MLtStep`). -/
theorem m_lt_spec (x y : U64) (hx : x.val < 2 ^ 53) (hy : y.val < 2 ^ 52) :
    m x y ⦃ (r : U128) => r.val = x.val * y.val ∧ r.val < 2 ^ 105 ⦄ := by
  unfold m
  step*

end e04.scalar

/- Registered once, here; activated with `open scoped Helpers.MLtStep`. -/
namespace Helpers.MLtStep
attribute [scoped step] e04.scalar.m_lt_spec
end Helpers.MLtStep
