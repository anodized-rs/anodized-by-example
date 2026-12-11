module
public import Arithmetic.Model
public import Arithmetic.Scalar.Model
public import Arithmetic.External
public section

open Aeneas Aeneas.Std Result Aeneas.Std.WP curve25519
open e04.scalar (Scalar52)

namespace e04.scalar

@[step]
theorem m_spec (x y : U64) :
    m x y ⦃ (r : U128) =>
      r.val = x.val * y.val ⦄ := by
  unfold m
  step*

/-- `m` on a 53-bit and a 52-bit factor, with the bound on the product (for the limb products,
activated with `open scoped Helpers.MLtStep`). -/
theorem m_lt_spec (x y : U64) (hx : x.val < 2 ^ 53) (hy : y.val < 2 ^ 52) :
    m x y ⦃ (r : U128) => r.val = x.val * y.val ∧ r.val < 2 ^ 105 ⦄ := by
  step*

end e04.scalar

/- Registered once, here; activated with `open scoped Helpers.MLtStep`. -/
namespace Helpers.MLtStep
attribute [scoped step] e04.scalar.m_lt_spec
end Helpers.MLtStep
