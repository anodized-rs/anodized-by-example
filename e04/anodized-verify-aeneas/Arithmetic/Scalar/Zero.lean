module
public import Arithmetic.Model
public import Arithmetic.Scalar.Model
public import Arithmetic.Helpers.Montgomery
public section

open Aeneas Aeneas.Std Result Aeneas.Std.WP curve25519
open e04.scalar (Scalar52)

open e04.scalar.constant_specs.Scalar52 (ZERO)

namespace e04.scalar.Scalar52

theorem ZERO_spec :
    Scalar52.asNat ZERO = 0 ∧ ZERO.LimbsLt 52 := by
  unfold ZERO
  simp only [scalar.Scalar52.asNat_def, Array.asNat_def]
  decide

end e04.scalar.Scalar52
