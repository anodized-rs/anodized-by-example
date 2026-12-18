import translation.Funs

open Aeneas Std.Result
open e01

attribute [step_simps] e01.anodized.__.eval e01.anodized.__.apply_keep
  __anodized_fn_requires_f1 __anodized_fn_ensures_f1
  __anodized_fn_requires_f2 __anodized_fn_ensures_f2
  __anodized_fn_requires_f4 __anodized_fn_ensures_f4
  __anodized_fn_requires_f4.closure.Insts.CoreOpsFunctionFnTupleBool.call
  __anodized_fn_ensures_f2.closure.Insts.CoreOpsFunctionFnTupleU8PairBoolU8.call
  __anodized_fn_ensures_f2.closure.closure.Insts.CoreOpsFunctionFnTupleBool.call
  __anodized_fn_ensures_f4.closure.Insts.CoreOpsFunctionFnTupleU8PairBoolU8.call
  __anodized_fn_ensures_f4.closure.closure.Insts.CoreOpsFunctionFnTupleBool.call

theorem fn_pre_implies_post_f1 : ∀ x, __anodized_fn_requires_f1 x = ok true →
    f1 x ⦃ result => __anodized_fn_ensures_f1 x x result = ok true ⦄ := by
  intro x _
  simp [f1, __anodized_fn_ensures_f1]

theorem fn_pre_implies_post_f2 : __anodized_fn_requires_f2 = ok true →
    f2 ⦃ result => __anodized_fn_ensures_f2 () result = ok true ⦄ := by
  intro _
  unfold f2
  step*
  simp

theorem fn_pre_implies_post_f4 : ∀ x, __anodized_fn_requires_f4 x = ok true →
    f4 x ⦃ result => __anodized_fn_ensures_f4 x x result = ok true ⦄ := by
  intro x hx
  -- precondition `x > 0`
  simp only [step_simps] at hx
  unfold f4
  step*
  simp
  scalar_tac

theorem fn_pre_implies_post_flip : ∀ x, __anodized_fn_requires_flip x = ok (true, x) →
    e01.flip x ⦃ x' => __anodized_fn_ensures_flip x' x () = ok (true, x', x) ⦄ := by
  intro x _
  cases x <;> simp [e01.flip, __anodized_fn_ensures_flip, anodized.__.eval,
    __anodized_fn_ensures_flip.closure.Insts.CoreOpsFunctionFnTupleBool.call,
    __anodized_fn_ensures_flip.closure_1.Insts.CoreOpsFunctionFnTupleBool.call]
