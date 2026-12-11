module
public import Arithmetic.Model
public section

open Aeneas Aeneas.Std Result Aeneas.Std.WP curve25519
open e04.field (FieldElement51)

namespace e04.field.FieldElement51

open e04.field.constructors.FieldElement51 (from_limbs)
@[step]
theorem from_limbs_spec (limbs : Array U64 5#usize) :
    from_limbs limbs ⦃ (r : FieldElement51) =>
      r = limbs ⦄ := by
  unfold from_limbs
  step*
end e04.field.FieldElement51
