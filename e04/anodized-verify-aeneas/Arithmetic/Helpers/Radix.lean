module
public import Arithmetic.Scalar.Model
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
