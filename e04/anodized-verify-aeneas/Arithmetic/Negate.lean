module
public import SpecModels
public import Arithmetic.Model
public import Arithmetic.Reduce
public import Arithmetic.SixteenP
public import Arithmetic.Helpers.AsNat
public section

open Aeneas Aeneas.Std Result Aeneas.Std.WP curve25519
open e04.field (FieldElement51)

namespace e04.field.FieldElement51

/-- The closure of `negate`: limb `i` of `16 p - self`. -/
@[local step]
private theorem negate.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU64.call_mut_spec
    (c : negate.closure) (i : Usize) (hi : i.val < 5) (hc : c[i.val]!.val < 2 ^ 54) :
    negate.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU64.call_mut c i
      ⦃ (r : U64) (c' : negate.closure) =>
        r.val + c[i.val]!.val = SIXTEEN_P[i.val]!.val ∧ c' = c ⦄ := by
  have h16 : 2 ^ 55 ≤ SIXTEEN_P[i.val]!.val + 304 :=
    (show ∀ j < 5, 2 ^ 55 ≤ SIXTEEN_P[j]!.val + 304 by unfold SIXTEEN_P; decide) i.val hi
  simp (disch := scalar_tac) only [Array.getElem!_Nat_eq, getElem!_pos] at hc h16 ⊢
  unfold negate.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU64.call_mut
  step*

open Anodized e04

theorem _root_.fn_pre_implies_post_field_FieldElement51_negate (self : field.FieldElement51) :
    field.FieldElement51.__anodized_fn_requires_negate self = ok (true, self) →
    field.FieldElement51.negate self ⦃ self' =>
      field.FieldElement51.__anodized_fn_ensures_negate self' self () = ok (true, self', self) ⦄ := by
  intro hpre
  have hself : self.LimbsLt 54 := by read_contract hpre
  unfold negate
  apply spec_bind (core.array.from_fn.spec 5#usize _ self (fun _ c => c = self)
    (fun i x => x.val + self[i]!.val = SIXTEEN_P[i]!.val) rfl fun i c hi hc => ?_)
  · rintro a ha
    have hlimbs : ∀ i : ℕ, i < 5 → a[i]!.val + self[i]!.val = SIXTEEN_P[i]!.val := fun i hi => by
      rw [Array.getElem!_Nat_eq, getElem!_pos a.val i (by simpa using hi)]
      exact ha i (by simpa using hi)
    have_contract reduce := fn_pre_implies_post_field_FieldElement51_reduce a
    step with reduce as ⟨r, hr_lt, hr_2p, hr⟩
    have hsum : FieldElement51.asNat a + self.asNat = FieldElement51.asNat SIXTEEN_P :=
      by simpa only [field.FieldElement51.asNat_def] using
        Array.asNat_add_eq 51 a self SIXTEEN_P hlimbs
    have hvalue : (r.asNat + self.asNat) % curve25519.p = 0 := by
      have_contract h16 := fn_pre_implies_post_field_sixteen_p
      rw [Nat.add_mod, hr, ← Nat.add_mod, hsum, h16.1, Nat.mul_mod_left]
    clear ha hlimbs hsum
    check_contract
  · subst hc
    exact negate.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU64.call_mut_spec c i hi
      (hself i.val hi)

end e04.field.FieldElement51
