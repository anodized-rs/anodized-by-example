module
public import Proofs.Scalar.Model
public section

/-! The group order in radix `2^52` and the Montgomery constants modulo the group order. -/

namespace curve25519

/-- `L` in radix `2^52`, the representation of dalek's `Scalar52`. -/
theorem L_eq_limbs :
    L = 671914833335277 + 2 ^ 52 * 3916664325105025 + 2 ^ 104 * 1367801 + 2 ^ 156 * 0
      + 2 ^ 208 * 17592186044416 := by
  rw [L_eq_numeral]
  decide

theorem L_mod_two_pow_52 : L % 2 ^ 52 = 671914833335277 := by rw [L_eq_numeral]; decide

/-- The Montgomery radix `2^260` modulo `L`. -/
theorem two_pow_260_mod_L :
    2 ^ 260 % L =
      7237005577332262213973186563042994233755083008372585100823854863819240236781 := by
  rw [L_eq_numeral]
  decide +kernel

theorem two_pow_520_mod_L :
    2 ^ 520 % L =
      4185850391763183796333492317919282507600454137915443218209456916606550724923 := by
  rw [L_eq_numeral]
  decide +kernel

end curve25519

/-! # Facts about the Montgomery radix `R = 2^260` modulo `L` -/

namespace e04

theorem scalar.L_lt_montgomeryRadix : curve25519.L < scalar.montgomeryRadix :=
  scalar.montgomeryRadix_def ▸ curve25519.L_lt_two_pow_260

/-- The sum of two scalars below `L` does not wrap around. -/
theorem scalar.two_mul_L_lt_montgomeryRadix : 2 * curve25519.L < scalar.montgomeryRadix := by
  have h (k : ℕ) (hk : 254 ≤ k) : 2 * curve25519.L < 2 ^ k :=
    calc 2 * curve25519.L < 2 * 2 ^ 253 :=
        Nat.mul_lt_mul_of_pos_left curve25519.L_lt_two_pow_253 (by decide)
      _ = 2 ^ 254 := Nat.pow_succ'.symm
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
  exact scalar.montgomeryRadix_def ▸ h 260 (by decide)

/-- `L` is odd, so the Montgomery radix is invertible modulo `L`. -/
theorem scalar.montgomeryRadix_coprime_L : Nat.Coprime scalar.montgomeryRadix curve25519.L := by
  have h (k : ℕ) : Nat.Coprime (2 ^ k) curve25519.L :=
    Nat.Coprime.pow_left k (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr curve25519.L_mod_two))
  exact scalar.montgomeryRadix_def ▸ h 260

theorem scalar.montgomeryRadix_mod_L :
    scalar.montgomeryRadix % curve25519.L =
      7237005577332262213973186563042994233755083008372585100823854863819240236781 := by
  rw [scalar.montgomeryRadix_def, curve25519.two_pow_260_mod_L]

theorem scalar.montgomeryRadix_sq_mod_L :
    scalar.montgomeryRadix ^ 2 % curve25519.L =
      4185850391763183796333492317919282507600454137915443218209456916606550724923 := by
  rw [scalar.montgomeryRadix_def, ← pow_mul, curve25519.two_pow_520_mod_L]

end e04

open curve25519

namespace e04.scalar

/-- Multiplication by the Montgomery radix can be cancelled modulo `L`. -/
theorem mod_L_of_mul_montgomeryRadix {x y : ℕ}
    (h : x * montgomeryRadix % L = y * montgomeryRadix % L) : x % L = y % L :=
  Nat.ModEq.cancel_right_of_coprime montgomeryRadix_coprime_L.symm h

/-- A Montgomery product with `RR = R^2 mod L` multiplies by `R` modulo `L`. -/
theorem mod_L_of_mul_montgomeryRadix_eq_mul_RR {r x : ℕ}
    (h : r * montgomeryRadix % L = x * (montgomeryRadix ^ 2 % L) % L) :
    r % L = x * montgomeryRadix % L := by
  rw [← Nat.mod_mod (x * montgomeryRadix) L]
  apply mod_L_of_mul_montgomeryRadix
  rw [h, Nat.mul_mod_mod, Nat.mod_mul_mod, Nat.mul_assoc, ← Nat.pow_two]

end e04.scalar
