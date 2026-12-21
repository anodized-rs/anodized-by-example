module
public import SpecModels
public import Arithmetic.Model
public import Arithmetic.Helpers.StepSpecs
public import Arithmetic.Helpers.Array
public section

open Aeneas Aeneas.Std Result Aeneas.Std.WP curve25519
open e04.field (FieldElement51)

namespace e04.field

open scoped Helpers.IndexStep in
/-- The loop of `add_assign` adds the limbs one by one. -/
@[local step]
private theorem add_assign_loop_spec (self rhs : FieldElement51)
    (hself : self.LimbsLt 54) (hrhs : rhs.LimbsLt 54) :
    add_assign_loop { start := 0#usize, «end» := 5#usize } self rhs ⦃ (r : FieldElement51) =>
      ∀ i : ℕ, i < 5 → r[i]!.val = self[i]!.val + rhs[i]!.val ⦄ := by
  unfold add_assign_loop
  apply loop.spec_decr_nat (measure := fun (iter, _, _) => 5 - iter.start.val)
    (inv := fun (iter, a, b) => b = rhs ∧ iter.end = 5#usize ∧ iter.start.val ≤ 5 ∧
      (∀ i < iter.start.val, a[i]!.val = self[i]!.val + rhs[i]!.val) ∧
      ∀ i : ℕ, i < 5 → iter.start.val ≤ i → a[i]! = self[i]!)
  · rintro ⟨iter, a, b⟩ ⟨hb, hend, hstart, hlo, hhi⟩
    subst hb
    unfold add_assign_loop.body
    by_cases hlt : iter.start.val < 5
    · step with core.iter.range.IteratorRange.next_Usize_some_spec as ⟨o, iter1, ho, hstart1, hend1⟩
      subst ho
      step*
      subst_vars
      refine ⟨by agrind, by agrind, fun j hj => ?_, fun j hj hsj => ?_, by agrind⟩
      · by_cases hjs : iter.start.val = j
        · rw [Array.getElem!_Nat_set_eq _ _ _ _ ⟨hjs, by scalar_tac⟩]
          agrind
        · rw [Array.getElem!_Nat_set_ne _ _ _ _ hjs]
          agrind
      · rw [Array.getElem!_Nat_set_ne _ _ _ _ (by scalar_tac)]
        agrind
    · step*
  · simp

open Anodized e04

theorem _root_.fn_pre_implies_post_field_add_assign (a : field.FieldElement51) (b : field.FieldElement51) :
    field.__anodized_fn_requires_add_assign a b = ok (true, a) →
    field.add_assign a b ⦃ a' =>
      field.__anodized_fn_ensures_add_assign a' b (a, b) () = ok (true, a', a) ⦄ := by
  intro h
  unfold field.add_assign
  step with add_assign_loop_spec <;> first | check_contract | read_contract h

end e04.field
