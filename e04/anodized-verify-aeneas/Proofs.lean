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
import Arithmetic.Scalar.Zero

open Aeneas Std Result e04 Anodized

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
set_option exponentiation.threshold 520

-- The backend theorem supplies the implementation result. The Rust precondition
-- discharges its hypotheses, and the result discharges the Rust postcondition.
local macro "use_backend " spec:term : tactic => `(tactic|(
  intro h
  step with $spec <;> first | check_contract | read_contract h))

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

theorem fn_pre_implies_post_field_FieldElement51_reduce (limbs) :
    contract field.FieldElement51.reduce limbs := by
  use_backend field.FieldElement51.reduce_spec

theorem fn_pre_implies_post_field_mul_m (x y) :
    contract field.mul.m x y := by
  use_backend field.mul.m_spec

theorem fn_pre_implies_post_field_square_limbs_m (x y) : contract field.square_limbs.m x y :=
  fn_pre_implies_post_field_mul_m x y

theorem fn_pre_implies_post_field_square_limbs (a) : contract field.square_limbs a := by
  use_backend field.square_limbs_spec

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

theorem fn_pre_implies_post_field_load8_at (input i) : contract field.load8_at input i := by
  intro h
  have hi : i.val + 8 ≤ input.length := by read_contract h
  unfold field.load8_at
  step with field.FieldElement51.load8_at_spec input i hi as ⟨r, hr⟩
  rw [eq_ok_iff]
  step as ⟨x, hx⟩
  step as ⟨stop, hstop⟩
  step as ⟨window, hwindow, hlen⟩
  have hvalue : limbValue window.val 8 window.val.length = r.val := by
    have hw : window.val.length = 8 := by scalar_tac
    rw [hw, limbValue, hr]
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.mem_range] at hj
    rw [hwindow, List.getElem!_slice _ _ _ _ (by scalar_tac), Slice.getElem!_Nat_eq]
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

theorem fn_pre_implies_post_field_sixteen_p : contract field.sixteen_p := by
  intro _
  unfold field.sixteen_p
  obtain ⟨hv, hlo, hb⟩ := field.SIXTEEN_P_spec
  simp only [Std.WP.spec_ok]
  check_contract

theorem fn_pre_implies_post_constants_order : contract constants.order := by
  intro _
  unfold constants.order
  obtain ⟨hv, hb⟩ := constants.L_spec
  simp only [Std.WP.spec_ok]
  check_contract

theorem fn_pre_implies_post_constants_lfactor : contract constants.lfactor := by
  intro _
  unfold constants.lfactor
  obtain ⟨hb, hv⟩ := constants.LFACTOR_spec
  simp only [Std.WP.spec_ok, eq_ok_iff]
  step*
  simp only [*, decide_eq_true_eq]
  rw [Int.tmod_eq_emod_of_nonneg (by positivity)]
  exact_mod_cast hv

theorem fn_pre_implies_post_constants_r : contract constants.r := by
  intro _
  unfold constants.r
  obtain ⟨hv, hb⟩ := constants.R_spec
  simp only [Std.WP.spec_ok]
  check_contract

theorem fn_pre_implies_post_constants_rr : contract constants.rr := by
  intro _
  unfold constants.rr
  obtain ⟨hv, hb⟩ := constants.RR_spec
  simp only [Std.WP.spec_ok]
  check_contract

/-! ### Scalar operations -/

theorem fn_pre_implies_post_scalar_m (x y) : contract scalar.m x y :=
  fn_pre_implies_post_field_mul_m x y

theorem fn_pre_implies_post_scalar_Scalar52_add (a b) : contract scalar.Scalar52.add a b := by
  use_backend scalar.Scalar52.add_spec

theorem fn_pre_implies_post_scalar_Scalar52_sub (a b) : contract scalar.Scalar52.sub a b := by
  use_backend scalar.Scalar52.sub_spec

theorem fn_pre_implies_post_scalar_Scalar52_mul_internal (a b) :
    contract scalar.Scalar52.mul_internal a b := by
  use_backend scalar.Scalar52.mul_internal_spec

theorem fn_pre_implies_post_scalar_Scalar52_square_internal (a) :
    contract scalar.Scalar52.square_internal a := by
  use_backend scalar.Scalar52.square_internal_spec

theorem fn_pre_implies_post_scalar_Scalar52_montgomery_reduce (limbs) :
    contract scalar.Scalar52.montgomery_reduce limbs := by
  use_backend scalar.Scalar52.montgomery_reduce_spec

theorem fn_pre_implies_post_scalar_Scalar52_montgomery_mul (a b) :
    contract scalar.Scalar52.montgomery_mul a b := by
  use_backend scalar.Scalar52.montgomery_mul_spec

theorem fn_pre_implies_post_scalar_Scalar52_montgomery_reduce_part1 (sum) :
    contract scalar.Scalar52.montgomery_reduce.part1 sum := by
  intro h
  have hsum : sum.val + 2 ^ 104 ≤ 2 ^ 128 := by read_contract h
  step with scalar.Scalar52.montgomery_reduce.part1_lt_spec as ⟨result, hcarry, hword, _⟩
  obtain ⟨carry, word⟩ := result
  check_contract

theorem fn_pre_implies_post_scalar_Scalar52_montgomery_reduce_part2 (sum) :
    contract scalar.Scalar52.montgomery_reduce.part2 sum := by
  intro _
  step with scalar.Scalar52.montgomery_reduce.part2_spec as ⟨result, hcarry, hword⟩
  obtain ⟨carry, word⟩ := result
  check_contract

theorem fn_pre_implies_post_scalar_Scalar52_conditional_add_l (self : scalar.Scalar52) (condition : Bool) :
    scalar.Scalar52.__anodized_fn_requires_conditional_add_l self condition = ok (true, self) →
    scalar.Scalar52.conditional_add_l self condition ⦃ (carry : Std.U64) (self' : scalar.Scalar52) =>
      scalar.Scalar52.__anodized_fn_ensures_conditional_add_l self' condition (self, condition) carry =
        ok (true, self', self) ⦄ := by
  intro h
  have hself : self.LimbsLt 52 := by read_contract h
  step with scalar.Scalar52.conditional_add_l_carry_spec as ⟨carry, r, hsum, htop, hbound⟩
  rw [eq_ok_iff]
  step as ⟨bound, hb⟩
  have hvalid : bound = true := by
    simpa only [hb, decide_eq_true_eq, scalar.Scalar52.LimbsLt, Array.getElem!_Nat_eq] using hbound
  rw [ite_eq_left hvalid]
  step as ⟨power, hpower⟩
  step as ⟨mask, hmask⟩
  have hmask' : mask.val = 2 ^ 52 - 1 := by scalar_tac
  step with UScalar.and_two_pow_sub_one_spec carry mask 52 hmask' as ⟨low, hlow⟩
  step with Array.index_usize_getElem!_spec as ⟨top, hindex⟩
  have heq : low = top := by
    apply UScalar.eq_of_val_eq
    rw [hlow, hindex, htop]
  simp only [heq, decide_true, ite_true]
  step*
  simp only [scalar.Scalar52.asNat_def, asNat_eq_limbValue] at hsum
  have hflag : condition.toNat = if condition then 1 else 0 := by cases condition <;> rfl
  simp only [*, decide_eq_true_eq, Nat.shiftRight_eq_div_pow, Array.val_to_slice,
    Array.length_eq, ← Int.natCast_mul, ← Int.natCast_add]

/-! ### Adapters -/

theorem fn_pre_implies_post_scalar_index (a index) : contract scalar.index a index := by
  unfold scalar.index
  intro h
  have hi : index.val < 5 := by read_contract h
  step with scalar.Scalar52.Insts.CoreOpsIndexIndexUsizeU64.index_spec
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
  intro _
  unfold scalar.zero
  obtain ⟨hv, hb⟩ := scalar.Scalar52.ZERO_spec
  simp only [Std.WP.spec_ok]
  check_contract
