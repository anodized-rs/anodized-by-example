import Contracts.Tools
import Contracts.PredicateLoops
import Arithmetic.External

open Aeneas Std Result e04

theorem choice_valid_iff (c : subtle.Choice) : c.IsValid ↔ c.byte.val ≤ 1 := by
  constructor
  · rintro (h | h) <;> rw [h] <;> decide
  · intro h
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h with h | h
    · exact Or.inl (UScalar.eq_of_val_eq h)
    · exact Or.inr (UScalar.eq_of_val_eq h)

/-- Convert values in executable predicates to the natural-number representations used by
the arithmetic theorems. Rust's signed remainder agrees with modulo on these operands. -/
macro "contract_arith" : tactic => `(tactic|(
  simp_all +contextual [limbValue_asNat, wideValue_asNat, bytes32_asNat, bytes64_asNat,
    field.FieldElement51.asNat_def, scalar.Scalar52.asNat_def, field.FieldElement51.LimbsLt,
    scalar.Scalar52.LimbsLt, Array.getElem!_Nat_eq, getElem!_pos, curve25519.p_eq_numeral,
    curve25519.L_eq_numeral, scalar.montgomeryRadix_def, choice_valid_iff, pow_two, Nat.mul_assoc]
  all_goals try simp (disch := positivity) only [Int.tmod_eq_emod_of_nonneg] at *
  all_goals try norm_cast at *
  all_goals first | assumption | (repeat' constructor) <;> assumption | omega | grind))

macro "read_contract" h:term : tactic => `(tactic|(
  apply of_requires_true $h
  step* <;> contract_arith))

macro "check_contract" : tactic => `(tactic|(
  rw [eq_ok_iff]
  step* <;> contract_arith))
