module
public import translation.Funs
public import Aeneas.Std.Scalar.Bitwise
import Aeneas.Tactic.Step.StepStar
public section

/-! # Lemmas about bitwise operations

Masks, shifts and bitwise OR on machine integers and natural numbers. -/

open Aeneas Aeneas.Std Result Aeneas.Std.WP

namespace Aeneas.Std

/-- Masking with `2 ^ n - 1` keeps the low `n` bits. Activated with
`open scoped Helpers.MaskStep` (see `Proofs.Shared.StepSpecs`). -/
theorem UScalar.and_two_pow_sub_one_spec {ty : UScalarTy} (x m : UScalar ty) (n : ℕ)
    (hm : m.val = 2 ^ n - 1) :
    lift (x &&& m) ⦃ (r : UScalar ty) => r.val = x.val % 2 ^ n ⦄ := by
  step*
  simp only [*, UScalar.val_and, Nat.and_two_pow_sub_one_eq_mod]

/-- A power of two up to `2 ^ 64` divides the size of `U64`. -/
theorem U64.two_pow_dvd_size {n : ℕ} (hn : n ≤ 64) : 2 ^ n ∣ U64.size := by
  rw [show U64.size = 2 ^ 64 by simp [U64.size, U64.numBits]]
  exact Nat.pow_dvd_pow 2 hn

end Aeneas.Std

namespace Nat

/-- Or-ing in a value shifted above all bits of `acc` is addition. -/
theorem or_shiftLeft_eq_add_pow_mul {acc k : ℕ} (b : ℕ) (hacc : acc < 2 ^ k) :
    acc ||| b <<< k = acc + 2 ^ k * b := by
  rw [Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt hacc, Nat.shiftLeft_eq, Nat.mul_comm,
    Nat.add_comm]

/-- The bits of `x` from bit `a` on, when there are at most `n` of them. -/
theorem shiftRight_mod_eq_of_lt {x a n : ℕ} (hx : x < 2 ^ (a + n)) :
    x >>> a % 2 ^ n = x / 2 ^ a := by
  rw [Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt]
  rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos a), ← Nat.pow_add, Nat.add_comm]
  exact hx

/-- The bits of `x` from bit `a` on, split at bit `a + n`. -/
theorem shiftRight_mod_add_mul_div (x a n : ℕ) :
    x >>> a % 2 ^ n + 2 ^ n * (x / 2 ^ (a + n)) = x / 2 ^ a := by
  rw [Nat.shiftRight_eq_div_pow, Nat.pow_add, ← Nat.div_div_eq_div_mul, Nat.mod_add_div]

/-- The bits of `x` from bit `a` on (fewer than `b` of them) or-ed with `y` shifted up by `b`, cut
to `m + b` bits: the shifted `y` may first be reduced modulo any multiple `M` of `2 ^ (m + b)`. -/
theorem shiftRight_or_shiftLeft_mod {x a b m M : ℕ} (y : ℕ) (hx : x < 2 ^ (a + b))
    (hM : 2 ^ (m + b) ∣ M) :
    (x >>> a ||| y <<< b % M) % 2 ^ (m + b) = x / 2 ^ a + 2 ^ b * (y % 2 ^ m) := by
  have hlt : x / 2 ^ a < 2 ^ b := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos a), ← Nat.pow_add, Nat.add_comm]
    exact hx
  rw [Nat.or_mod_two_pow, Nat.mod_mod_of_dvd _ hM, ← Nat.or_mod_two_pow, Nat.mul_comm,
    ← Nat.shiftLeft_eq, Nat.add_comm (x / 2 ^ a), Nat.shiftLeft_add_eq_or_of_lt hlt, Nat.or_comm]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_or, Nat.testBit_shiftRight,
    Nat.testBit_shiftLeft, Nat.testBit_div_two_pow]
  by_cases hi : i < m + b
  · by_cases hb : b ≤ i
    · have hbm : i - b < m := by omega
      simp [hi, hb, hbm, Nat.add_comm a i]
    · simp [hi, hb, Nat.add_comm a i]
  · have hbm : ¬ i - b < m := by omega
    have hxa : x.testBit (a + i) = false :=
      Nat.testBit_lt_two_pow (hx.trans_le (Nat.pow_le_pow_right (by omega) (by omega)))
    simp [hi, hbm, Nat.add_comm i a, hxa]

/-- `k` digits in radix `2 ^ w` of `x`, from bit `a` on, give the next `w * k` bits of `x`. -/
theorem sum_shiftRight_mod (x a w k : ℕ) :
    ∑ j ∈ Finset.range k, 2 ^ (w * j) * (x >>> (a + w * j) % 2 ^ w) = x >>> a % 2 ^ (w * k) := by
  induction k with
  | zero => simp [Nat.mod_one]
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, Nat.mul_succ, Nat.pow_add, Nat.mod_mul, Nat.shiftRight_add,
      Nat.shiftRight_eq_div_pow (x >>> a)]

end Nat
