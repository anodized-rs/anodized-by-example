module
public import SpecModels
public import Arithmetic.Model
public import Arithmetic.SquareLimbs
public section

open Aeneas Aeneas.Std Result Aeneas.Std.WP curve25519
open e04.field (FieldElement51)

namespace e04.field.FieldElement51
open Anodized e04

@[local step]
private theorem pow2k_loop_spec (k : U32) (a : Array U64 5#usize) (hk : 0 < k.val)
    (ha : FieldElement51.LimbsLt 54 a) :
    pow2k_loop k a ⦃ (r : Array U64 5#usize) =>
      FieldElement51.asNat r % curve25519.p = FieldElement51.asNat a ^ 2 ^ k.val % curve25519.p ∧
      FieldElement51.LimbsLt 52 r ⦄ := by
  unfold pow2k_loop
  apply loop.spec_decr_nat (measure := fun s => s.1.val)
    (inv := fun s => 0 < s.1.val ∧ s.1.val ≤ k.val ∧ FieldElement51.LimbsLt 54 s.2 ∧
      FieldElement51.asNat s.2 % curve25519.p = FieldElement51.asNat a ^ 2 ^ (k.val - s.1.val) % curve25519.p)
  · rintro ⟨k', a'⟩ ⟨hk0, hkk, ha', hmod⟩
    unfold pow2k_loop.body
    have_contract square := fn_pre_implies_post_field_square_limbs a'
    step with square ha' as ⟨a1, ha1, hsq⟩
    rw [← sq] at hsq
    step as ⟨k1, hk1⟩
    have hpow : FieldElement51.asNat a1 % curve25519.p =
        FieldElement51.asNat a ^ 2 ^ (k.val - k1.val) % curve25519.p := by
      have he : k.val - k1.val = k.val - k'.val + 1 := by scalar_tac
      rw [hsq, Nat.pow_mod, hmod, ← Nat.pow_mod, ← pow_mul, ← pow_succ, he]
    by_cases hz : k1 = 0#u32
    · have hk1z : k1.val = 0 := by simp [hz]
      simp only [hz, ite_true, WP.spec_ok]
      exact ⟨by simpa [hk1z] using hpow, ha1⟩
    · have hk1z : k1.val ≠ 0 := fun h => hz (by scalar_tac)
      simp only [hz, ite_false, WP.spec_ok]
      exact ⟨by scalar_tac, by scalar_tac, fun i hi => (ha1 i hi).trans (by norm_num), hpow,
        by scalar_tac⟩
  · exact ⟨hk, le_refl _, ha, by simp⟩

theorem _root_.fn_pre_implies_post_field_FieldElement51_pow2k (self k) :
    contract field.FieldElement51.pow2k self k := by
  intro h
  have hk : 0 < k.val := by read_contract h
  have hself : self.LimbsLt 54 := by read_contract h
  unfold pow2k
  step*
  check_contract

end e04.field.FieldElement51
