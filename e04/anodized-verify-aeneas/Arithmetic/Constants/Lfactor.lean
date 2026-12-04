module
public import Arithmetic.Model
public import Arithmetic.Helpers.Radix
public section

open Aeneas Aeneas.Std Result Aeneas.Std.WP
open e04.field (FieldElement51)
open e04.scalar (Scalar52)
open curve25519 (L_mod_two_pow_52)

namespace e04.constants

theorem LFACTOR_spec :
    LFACTOR.val < 2 ^ 52 ∧ (LFACTOR.val * curve25519.L + 1) % 2 ^ 52 = 0 := by
  unfold LFACTOR
  rw [Nat.add_mod, Nat.mul_mod, L_mod_two_pow_52]
  decide

end e04.constants
