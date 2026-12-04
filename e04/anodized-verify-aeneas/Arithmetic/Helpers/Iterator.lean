module
public import Arithmetic.Model
public import Aeneas.Std.RangeIter
public section

/-! Specifications for stepping through a reversed range of `usize` indices. -/

open Aeneas Aeneas.Std Aeneas.Std.WP

namespace Aeneas.Std.core.iter.adapters.rev.Rev

/-- `next` on a reversed `Usize` range that is not empty yields its last element. -/
theorem next_Usize_some_spec (it : core.iter.adapters.rev.Rev (core.ops.range.Range Usize))
    (hlt : it.iter.start.val < it.iter.end.val) :
    core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next
      (core.ops.range.Range.Insts.DoubleEndedIterator core.iter.range.StepUsize) it
    ⦃ (o : Option Usize) (it' : core.iter.adapters.rev.Rev (core.ops.range.Range Usize)) =>
      ∃ e : Usize, o = some e ∧ e.val + 1 = it.iter.end.val ∧ it'.iter.start = it.iter.start ∧
        it'.iter.end = e ⦄ := by
  unfold core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next
  have hb : (1#usize).val ≤ it.iter.end.val := by scalar_tac
  simp only [core.ops.range.Range.Insts.CoreIterTraitsDoubleEndedIterator.next_back,
    core.iter.range.UScalarStep, core.iter.range.UScalarStep.backward_checked, hb, ↓reduceDIte,
    bind_ok, uncurry, liftFun2, core.cmp.impls.PartialOrdUsize.lt, hlt, decide_true, ↓reduceIte,
    WP.spec_ok]
  exact ⟨_, rfl, by simp only [UScalar.ofNatCore_val_eq]; scalar_tac, rfl, rfl⟩

/-- `next` on an empty reversed `Usize` range yields `none`. -/
theorem next_Usize_none_spec (it : core.iter.adapters.rev.Rev (core.ops.range.Range Usize))
    (hge : it.iter.end.val ≤ it.iter.start.val) :
    core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next
      (core.ops.range.Range.Insts.DoubleEndedIterator core.iter.range.StepUsize) it
    ⦃ (o : Option Usize) (_ : core.iter.adapters.rev.Rev (core.ops.range.Range Usize)) =>
      o = none ⦄ := by
  unfold core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next
  have h_lt : ∀ a b : Usize, core.iter.range.StepUsize.partialOrdInst.lt a b
      = .ok (decide (a.val < b.val)) := fun _ _ => rfl
  simp only [core.ops.range.Range.Insts.CoreIterTraitsDoubleEndedIterator.next_back, h_lt,
    show ¬ it.iter.start.val < it.iter.end.val from Nat.not_lt.mpr hge, decide_false,
    Bool.false_eq_true, ↓reduceIte, bind_ok, uncurry, WP.spec_ok]
  exact rfl

end Aeneas.Std.core.iter.adapters.rev.Rev
