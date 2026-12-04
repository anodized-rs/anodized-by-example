module
public import Arithmetic.Model
public section

/-- A byte shifted by fewer than 8 bytes fits in 64 bits. -/
theorem Nat.byte_mul_two_pow_lt {x k : ℕ} (hx : x < 2 ^ 8) (hk : k < 8) :
    x * 2 ^ (8 * k) < 2 ^ 64 :=
  calc x * 2 ^ (8 * k) < 2 ^ 8 * 2 ^ (8 * k) := Nat.mul_lt_mul_of_pos_right hx (by positivity)
    _ = 2 ^ (8 * (k + 1)) := by ring
    _ ≤ 2 ^ 64 := Nat.pow_le_pow_right (by norm_num) (by omega)
