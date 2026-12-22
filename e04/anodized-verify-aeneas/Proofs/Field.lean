module
public import Proofs.Shared.LimbMul
public import Proofs.Field.Constants
public import Proofs.Field.AddAssign
public import Proofs.Field.FromBytes
public import Proofs.Field.Mul
public import Proofs.Field.Negate
public import Proofs.Field.Pow2k
public import Proofs.Field.Reduce
public import Proofs.Field.Square2
public import Proofs.Field.SquareLimbs
public import Proofs.Field.Sub
public import Proofs.Field.ToBytes
public section

open Aeneas Std Result e04 Anodized

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
set_option exponentiation.threshold 520

private theorem bind_eq_ok_iff {α β} {m : Result α} {k : α → Result β} {v : β} :
    Std.bind m k = ok v ↔ ∃ x, m = ok x ∧ k x = ok v := by
  cases m <;> simp

-- Match the extracted pre- and postconditions of a delegating operation and its callee.
local macro "use_contract " spec:term : tactic => `(tactic|(
  intro h
  apply Std.WP.spec_mono ($spec ?_)
  · intro r hr
    simpa [step_simps, bind_eq_ok_iff] using hr
  · simpa [step_simps, bind_eq_ok_iff] using h))

-- The extracted square_limbs contract evaluates the same operand twice.
private theorem repeated_result {α} {m : Result α} {p : α → α → Prop} :
    (∃ x, m = ok x ∧ ∃ y, m = ok y ∧ p x y) ↔ ∃ x, m = ok x ∧ p x x := by
  cases m <;> simp

theorem fn_pre_implies_post_field_FieldElement51_square (self) :
    contract field.FieldElement51.square self := by
  intro h
  simpa [field.FieldElement51.square, step_simps, Std.lift, bind_eq_ok_iff, repeated_result] using
    fn_pre_implies_post_field_square_limbs self h

theorem fn_pre_implies_post_field_from_limbs (input) : contract field.from_limbs input := by
  intro _
  simp only [field.from_limbs, field.FieldElement51.from_limbs, Std.WP.spec_ok, eq_ok_iff]
  step*

theorem fn_pre_implies_post_field_add (a b) : contract field.add a b := by
  use_contract fn_pre_implies_post_field_add_assign a b

theorem fn_pre_implies_post_field_sub_assign (a : field.FieldElement51) (b : field.FieldElement51) :
    field.__anodized_fn_requires_sub_assign a b = ok (true, a) →
    field.sub_assign a b ⦃ a' =>
      field.__anodized_fn_ensures_sub_assign a' b (a, b) () = ok (true, a', a) ⦄ := by
  use_contract fn_pre_implies_post_field_sub a b

theorem fn_pre_implies_post_field_mul_assign (a : field.FieldElement51) (b : field.FieldElement51) :
    field.__anodized_fn_requires_mul_assign a b = ok (true, a) →
    field.mul_assign a b ⦃ a' =>
      field.__anodized_fn_ensures_mul_assign a' b (a, b) () = ok (true, a', a) ⦄ := by
  use_contract fn_pre_implies_post_field_mul a b

theorem fn_pre_implies_post_field_neg (a) : contract field.neg a := by
  use_contract fn_pre_implies_post_field_FieldElement51_negate a
