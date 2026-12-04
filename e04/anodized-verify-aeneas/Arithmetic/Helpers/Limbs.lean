module
public import Arithmetic.Helpers.AsNat
public section
open Aeneas Aeneas.Std
namespace e04
/-- The value of a `FieldElement51` from its five limbs. -/
theorem field.FieldElement51.asNat_eq (a : field.FieldElement51) :
    a.asNat = a[0]!.val + 2 ^ 51 * a[1]!.val + 2 ^ 102 * a[2]!.val + 2 ^ 153 * a[3]!.val
      + 2 ^ 204 * a[4]!.val := by
  simp only [field.FieldElement51.asNat_def, Array.asNat_five]


end e04
