import AnodizedModel
import SpecModels
import Arithmetic
import Arithmetic.AddAssign
import Arithmetic.FromBytes
import Arithmetic.Mul
import Arithmetic.Negate
import Arithmetic.Pow2k
import Arithmetic.Square2
import Arithmetic.SquareLimbs
import Arithmetic.Sub
import Arithmetic.Scalar.AsMontgomery
import Arithmetic.Scalar.ConditionalAddL
import Arithmetic.Scalar.FromBytes
import Arithmetic.Scalar.FromBytesWide
import Arithmetic.Scalar.FromMontgomery
import Arithmetic.Scalar.MontgomerySquare
import Arithmetic.Scalar.Mul
import Arithmetic.Scalar.Shr1Assign
import Arithmetic.Scalar.Square
import Arithmetic.Scalar.ToBytes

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

/-! ### Field operations -/

theorem fn_pre_implies_post_field_mul_m (x y) :
    contract field.mul.m x y := by
  intro _
  unfold field.mul.m
  step*
  check_contract

theorem fn_pre_implies_post_field_square_limbs_m (x y) : contract field.square_limbs.m x y :=
  fn_pre_implies_post_field_mul_m x y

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

/-! ### Constants -/

local macro "check_field_constant " f:ident c:ident : tactic => `(tactic|(
  intro _
  unfold $f $c field.FieldElement51.from_limbs
  simp only [Std.WP.spec_ok, eq_ok_iff]
  step as ⟨bound, hb⟩
  have hvalid : bound = true := by rw [hb]; decide
  rw [ite_eq_left hvalid]
  step*
  simp_all [limbValue]
  decide))

theorem fn_pre_implies_post_field_zero : contract field.zero := by
  check_field_constant field.zero field.FieldElement51.ZERO

theorem fn_pre_implies_post_field_one : contract field.one := by
  check_field_constant field.one field.FieldElement51.ONE

theorem fn_pre_implies_post_field_minus_one : contract field.minus_one := by
  check_field_constant field.minus_one field.FieldElement51.MINUS_ONE

theorem fn_pre_implies_post_constants_lfactor : contract constants.lfactor := by
  intro _
  unfold constants.lfactor constants.LFACTOR
  simp only [Std.WP.spec_ok, eq_ok_iff]
  step*
  all_goals simp_all [curve25519.L_eq_numeral]

/-! ### Scalar operations -/

theorem fn_pre_implies_post_scalar_m (x y) : contract scalar.m x y :=
  fn_pre_implies_post_field_mul_m x y

theorem fn_pre_implies_post_scalar_Scalar52_montgomery_reduce_part1 (sum) :
    contract scalar.Scalar52.montgomery_reduce.part1 sum := by
  intro h
  have hsum : sum.val + 2 ^ 104 ≤ 2 ^ 128 := by read_contract h
  step with scalar.Scalar52.montgomery_reduce.part1_lt_spec as ⟨result, hcarry, hword, _⟩
  obtain ⟨carry, word⟩ := result
  check_contract

/-! ### Adapters -/

theorem fn_pre_implies_post_scalar_index (a index) : contract scalar.index a index := by
  unfold scalar.index scalar.Scalar52.Insts.CoreOpsIndexIndexUsizeU64.index
  intro h
  have hi : index.val < 5 := by read_contract h
  step with Array.index_usize_getElem!_spec
  check_contract

theorem fn_pre_implies_post_scalar_index_mut (a index new) :
    contract scalar.index_mut a index new := by
  intro h
  have hindex : index.val < 5 := by read_contract h
  unfold scalar.index_mut
  step with scalar.Scalar52.Insts.CoreOpsIndexIndexMutUsizeU64.index_mut_spec
  simp only [*]
  check_contract

theorem fn_pre_implies_post_scalar_zero : contract scalar.zero := by
  simp_contract
  unfold scalar.Scalar52.ZERO
  simp only [scalar.Scalar52.asNat_def, Array.asNat_def]
  decide
