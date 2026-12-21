module
public import SpecModels
public import Arithmetic.Model
public import Arithmetic.Reduce
public import Arithmetic.SixteenP
public import Arithmetic.Helpers.AsNat
public section

open Aeneas Aeneas.Std Result Aeneas.Std.WP curve25519
open e04.field (FieldElement51)

namespace e04.field

/-- The closure of `sub`: limb `i` of `self + 16 p - rhs`. -/
@[local step]
private theorem sub.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU64.call_mut_spec
    (self rhs : FieldElement51) (i : Usize) (hi : i.val < 5)
    (hself : self[i.val]!.val < 2 ^ 54) (hrhs : rhs[i.val]!.val < 2 ^ 54) :
    sub.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU64.call_mut (self, rhs) i
      ⦃ (r : U64) (c' : sub.closure) =>
        r.val + rhs[i.val]!.val = self[i.val]!.val + SIXTEEN_P[i.val]!.val ∧
          c' = (self, rhs) ⦄ := by
  have h16 : 2 ^ 55 ≤ SIXTEEN_P[i.val]!.val + 304 :=
    (show ∀ j < 5, 2 ^ 55 ≤ SIXTEEN_P[j]!.val + 304 by unfold SIXTEEN_P; decide) i.val hi
  have h16' := (show FieldElement51.LimbsLt 55 SIXTEEN_P by unfold SIXTEEN_P; decide) i.val hi
  simp (disch := scalar_tac) only [Array.getElem!_Nat_eq, getElem!_pos] at hself hrhs h16 h16' ⊢
  unfold sub.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU64.call_mut
  step*

open Anodized e04

theorem _root_.fn_pre_implies_post_field_sub (self rhs) :
    contract field.sub self rhs := by
  intro hpre
  have hself : self.LimbsLt 54 := by read_contract hpre
  have hrhs : rhs.LimbsLt 54 := by read_contract hpre
  unfold sub
  apply spec_bind (core.array.from_fn.spec 5#usize _ (self, rhs) (fun _ c => c = (self, rhs))
    (fun i x => x.val + rhs[i]!.val = self[i]!.val + SIXTEEN_P[i]!.val) rfl
    fun i c hi hc => ?_)
  · rintro a ha
    have hlimbs : ∀ i : ℕ, i < 5 → a[i]!.val + rhs[i]!.val = self[i]!.val + SIXTEEN_P[i]!.val :=
      fun i hi => by
        rw [Array.getElem!_Nat_eq, getElem!_pos a.val i (by simpa using hi)]
        exact ha i (by simpa using hi)
    have_contract reduce := fn_pre_implies_post_field_FieldElement51_reduce a
    step with reduce as ⟨r, hr_lt, hr_2p, hr⟩
    have hsum : FieldElement51.asNat a + rhs.asNat = self.asNat + FieldElement51.asNat SIXTEEN_P :=
      by simpa only [e04.field.FieldElement51.asNat_def] using
        Array.asNat_add_eq_add 51 a rhs self SIXTEEN_P hlimbs
    have hvalue : (r.asNat + rhs.asNat) % curve25519.p = self.asNat % curve25519.p := by
      have_contract h16 := fn_pre_implies_post_field_sixteen_p
      rw [Nat.add_mod, hr, ← Nat.add_mod, hsum, h16.1, Nat.add_mul_mod_self_right]
    clear ha hlimbs hsum
    check_contract
  · subst hc
    exact sub.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU64.call_mut_spec
      self rhs i hi (hself i.val hi) (hrhs i.val hi)

end e04.field
