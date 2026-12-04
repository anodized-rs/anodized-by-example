module
public import Arithmetic.Model
public import Arithmetic.Scalar.Model
public import Arithmetic.Helpers.Radix
public section

open Aeneas Aeneas.Std Result Aeneas.Std.WP
open e04.field (FieldElement51)
open e04.scalar (Scalar52)
open curve25519 (L_eq_limbs)

namespace e04.constants

theorem L_spec :
    Scalar52.asNat L = curve25519.L ∧ L.LimbsLt 52 := by
  unfold L
  simp only [scalar.Scalar52.asNat_def, Array.asNat_def]
  refine ⟨?_, by decide⟩
  rw [L_eq_limbs]
  decide

end e04.constants
