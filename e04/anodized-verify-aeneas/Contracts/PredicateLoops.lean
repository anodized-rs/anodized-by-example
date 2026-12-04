import SpecModels

open Aeneas Std Result e04

@[step] theorem array_u64_eq_self {n : Usize} (a : Std.Array U64 n) :
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU64 a a ⦃ b => b = true ⦄ := by
  unfold core.array.equality.PartialEqArray.eq
  simp only [ite_true]
  generalize a.val = xs
  induction xs with
  | nil => simp [pure]
  | cons x xs ih =>
    simpa [List.zip, List.zipWith, List.allM, core.cmp.PartialEqU64,
      core.cmp.impls.PartialEqU64.ne] using ih

@[step] theorem limb_sum_spec (r a b : field.FieldElement51)
    (h : ∀ i < 5, r[i]!.val = a[i]!.val + b[i]!.val) :
    specs.field.limb_sum r a b ⦃ result => result = true ⦄ := by
  unfold specs.field.limb_sum specs.field.limb_sum_loop
  apply Std.loop.spec_decr_nat (measure := fun s => 5 - s.1.start.val)
    (inv := fun s => s.1.start.val ≤ 5 ∧ s.1.«end».val = 5 ∧
      s.2.1 = r ∧ s.2.2.1 = a ∧ s.2.2.2 = b)
  · rintro ⟨it, _, _, _⟩ ⟨hle, hend, rfl, rfl, rfl⟩
    dsimp only at hle hend
    unfold specs.field.limb_sum_loop.body
    by_cases hlt : it.start.val < it.«end».val
    · step with (Std.core.iter.range.IteratorRange.next_Usize_some_spec it hlt)
      have hs := h it.start.val (by omega)
      simp (disch := scalar_tac) only [Array.getElem!_Nat_eq, getElem!_pos] at hs
      step*
    · step with (Std.core.iter.range.IteratorRange.next_Usize_none_spec it (by omega))
      step*
  · simp

@[step] theorem updated_limb_spec (a : scalar.Scalar52) (index : Usize) (new : U64) :
    specs.scalar.updated_limb (a.set index new) a index new ⦃ b => b = true ⦄ := by
  unfold specs.scalar.updated_limb specs.scalar.updated_limb_loop
  apply Std.loop.spec_decr_nat (measure := fun s => 5 - s.1.start.val)
    (inv := fun s => s.1.start.val ≤ 5 ∧ s.1.«end».val = 5 ∧
      s.2.1 = a.set index new ∧ s.2.2 = a)
  · rintro ⟨it, r, a1⟩ ⟨hle, hend, hr, ha⟩
    dsimp only at hle hend hr ha
    subst r a1
    unfold specs.scalar.updated_limb_loop.body
    by_cases hlt : it.start.val < it.«end».val
    · step with (Std.core.iter.range.IteratorRange.next_Usize_some_spec it hlt)
      step*
      all_goals simp_all
      all_goals split <;> step*
      all_goals simp_all [List.getElem_set]
      all_goals grind
    · step with (Std.core.iter.range.IteratorRange.next_Usize_none_spec it (by omega))
      step*
  · simp

/-- The Rust model maintains the residue after each squaring. -/
@[step] theorem repeated_square_spec (x : anodized_logic.arithmetic.int) (k : U32)
    (hx : 0 ≤ x.toInt) :
    specs.repeated_square x k ⦃ z => z.toInt = x.toInt ^ 2 ^ k.val % (curve25519.p : Int) ⦄ := by
  unfold specs.repeated_square
  step as ⟨m, hm⟩
  have hm' : m.toInt = (curve25519.p : Int) := by rw [hm, curve25519.p_eq_numeral]; norm_num
  step as ⟨m', hmcopy⟩
  step as ⟨r, hr⟩
  unfold specs.repeated_square_loop
  apply Std.loop.spec_decr_nat (measure := fun s => k.val - s.1.start.val)
    (inv := fun s => s.1.start.val ≤ k.val ∧ s.1.«end» = k ∧
      s.2.toInt = x.toInt ^ 2 ^ s.1.start.val % (curve25519.p : Int))
  · rintro ⟨it, acc⟩ ⟨hle, hend, hacc⟩
    dsimp only at hle hend hacc
    unfold specs.repeated_square_loop.body
    by_cases hlt : it.start.val < it.«end».val
    · step with (Std.core.iter.range.IteratorRange.next_U32_some_spec it hlt)
      step*
      simp_all only [Int.tmod_eq_emod_of_nonneg (mul_self_nonneg _)]
      refine ⟨by omega, trivial, ?_, by omega⟩
      rw [← Int.mul_emod, Nat.pow_succ 2 it.start.val, pow_mul, sq]
    · step with (Std.core.iter.range.IteratorRange.next_U32_none_spec it (by omega))
      step*
  · simp [hr, hmcopy, hm', Int.tmod_eq_emod_of_nonneg hx]
