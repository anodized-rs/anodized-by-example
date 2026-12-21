module
public import Proofs.Shared.Digits
public section

/-! # The value of a `Scalar52`, its limb bounds and the Montgomery radix -/

open Aeneas.Std

namespace e04

/-- The natural number represented by the five radix-2^52 limbs. -/
def scalar.Scalar52.asNat (self : scalar.Scalar52) : ℕ :=
  Array.asNat 52 self

theorem scalar.Scalar52.asNat_def (self : scalar.Scalar52) : self.asNat = Array.asNat 52 self := by
  unfold scalar.Scalar52.asNat
  rfl

/-- The Montgomery radix `2^260` of the scalar arithmetic; also the modulus at which the five
52-bit limbs of a `Scalar52` wrap around. Not exposed: use `montgomeryRadix_def`. -/
def scalar.montgomeryRadix : ℕ := 2 ^ 260

theorem scalar.montgomeryRadix_def : scalar.montgomeryRadix = 2 ^ 260 := by
  unfold scalar.montgomeryRadix
  rfl

/-- Every limb is `< 2^n`. -/
abbrev scalar.Scalar52.LimbsLt (n : ℕ) (self : scalar.Scalar52) : Prop :=
  ∀ i < 5, self[i]!.val < 2 ^ n

instance scalar.Scalar52.instDecidableLimbsLt (n : ℕ) (self : scalar.Scalar52) :
    Decidable (self.LimbsLt n) :=
  inferInstanceAs (Decidable (∀ i < 5, self[i]!.val < 2 ^ n))

attribute [scalar_tac_simps] scalar.Scalar52.LimbsLt

end e04

namespace curve25519
@[expose] def L : Nat := 2 ^ 252 + 27742317777372353535851937790883648493
theorem L_eq_numeral : L = 7237005577332262213973186563042994240857116359379907606001950938285454250989 := by decide
theorem L_pos : 0 < L := by decide
theorem L_lt_two_pow_253 : L < 2 ^ 253 := by decide
set_option exponentiation.threshold 260 in
theorem L_lt_two_pow_260 : L < 2 ^ 260 := by decide
theorem L_mod_two : L % 2 = 1 := by decide
end curve25519

theorem e04.scalar.Scalar52.asNat_eq (a : e04.scalar.Scalar52) :
    a.asNat = a[0]!.val + 2 ^ 52 * a[1]!.val + 2 ^ 104 * a[2]!.val + 2 ^ 156 * a[3]!.val
      + 2 ^ 208 * a[4]!.val := by
  simp only [e04.scalar.Scalar52.asNat_def, Array.asNat_five]

namespace e04.scalar

/-- Five limbs below `2 ^ 52` represent a number below the Montgomery radix. -/
theorem Scalar52.asNat_lt (a : Scalar52) (h : a.LimbsLt 52) :
    a.asNat < montgomeryRadix :=
  a.asNat_def ▸ (Array.asNat_lt 52 a h).trans_eq
    ((congrArg (2 ^ ·) (show 52 * (5#usize).val = 260 from rfl)).trans montgomeryRadix_def.symm)

end e04.scalar
