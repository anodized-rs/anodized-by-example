module
public import Arithmetic.Model
public section
open Aeneas Aeneas.Std Result
namespace e04.field.MulShared0FieldElement51SharedAFieldElement51FieldElement51.mul
@[step]
theorem m_spec (x y : U64) :
    m x y ⦃ (r : U128) =>
      r.val = x.val * y.val ⦄ := by
  unfold m
  step*

end e04.field.MulShared0FieldElement51SharedAFieldElement51FieldElement51.mul
