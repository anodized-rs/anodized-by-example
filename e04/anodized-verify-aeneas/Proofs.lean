import Lean
import SpecModels
import Arithmetic
import Arithmetic.Add
import Arithmetic.ConditionalAssign
import Arithmetic.ConditionalNegate
import Arithmetic.ConditionalSelect
import Arithmetic.ConditionalSwap
import Arithmetic.FromBytes
import Arithmetic.MinusOne
import Arithmetic.MulAssign
import Arithmetic.Neg
import Arithmetic.One
import Arithmetic.Pow2k
import Arithmetic.Square
import Arithmetic.Square2
import Arithmetic.SubAssign
import Arithmetic.Zero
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

open Aeneas Std Result e04

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
set_option exponentiation.threshold 520

-- Unfold the generated requires/ensures predicates and their closure calls.
open Lean Elab Command in
run_cmd
  let env ← getEnv
  let some idx := env.getModuleIdx? `translation.Funs | throwError "expected translation.Funs"
  let names := env.header.moduleData[idx.toNat]!.constNames.filter fun
    | n@(.str _ last) => last.startsWith "__anodized_fn_" ||
        ((last == "call" || last == "call_once") && n.toString.contains ".__anodized_fn_")
    | _ => false
  let ids := names.map mkIdent
  elabCommand (← `(attribute [local step_simps] $ids:ident*))

attribute [local step_simps] e04.anodized.__.eval e04.anodized.__.eval_once e04.anodized.__.apply_keep
  specs.field.value specs.scalar.value specs.field.limbs_lt specs.scalar.limbs_lt

-- The complete, independently stated types are checked in Obligations.lean.
open Lean in
local macro "contract " f:ident args:term:max* : term => do
  let .str ns fn := f.getId | Macro.throwError "expected a function name"
  let pre := mkIdent (ns.str ("__anodized_fn_requires_" ++ fn))
  let post := mkIdent (ns.str ("__anodized_fn_ensures_" ++ fn))
  `($pre $args* = ok true → $f $args* ⦃ result => $post $args* result = ok true ⦄)

private theorem of_requires_true {m : Result Bool} {P : Prop} (h : m = ok true)
    (hs : m ⦃ b => b = true → P ⦄) : P := by
  simp only [h, Std.WP.spec_ok] at hs
  exact hs trivial

private theorem eq_ok_iff {α} {m : Result α} {v : α} :
    m = ok v ↔ Std.WP.spec m (fun x => x = v) := by
  cases m <;> simp

private theorem asNat_eq_limbValue {ty : UScalarTy} {n : Usize} (a : Std.Array (UScalar ty) n) (bits : Nat) :
    a.asNat bits = limbValue a.val bits n.val := by
  simp [limbValue, Array.asNat_eq_sum, Array.getElem!_Nat_eq]

-- Keep digit sums symbolic while matching the backend arithmetic.
attribute [local irreducible] limbValue

private theorem choice_valid_iff (c : subtle.Choice) : c.IsValid ↔ c.byte.val ≤ 1 := by
  constructor
  · rintro (h | h) <;> rw [h] <;> decide
  · intro h
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h with h | h
    · exact Or.inl (UScalar.eq_of_val_eq h)
    · exact Or.inr (UScalar.eq_of_val_eq h)

/-- Convert values in executable predicates to the natural-number representations used by
the arithmetic theorems. Rust's signed remainder agrees with modulo on these operands. -/
local macro "contract_arith" : tactic => `(tactic|(
  simp_all +contextual [asNat_eq_limbValue,
    field.FieldElement51.asNat_def, scalar.Scalar52.asNat_def, field.FieldElement51.LimbsLt,
    scalar.Scalar52.LimbsLt, Array.getElem!_Nat_eq, getElem!_pos, curve25519.p_eq_numeral,
    curve25519.L_eq_numeral, scalar.montgomeryRadix_def, choice_valid_iff, pow_two, Nat.mul_assoc]
  all_goals try simp (disch := positivity) only [Int.tmod_eq_emod_of_nonneg] at *
  all_goals try norm_cast at *
  all_goals first | assumption | (repeat' constructor) <;> assumption | omega | grind))

local macro "read_contract" h:term : tactic => `(tactic|(
  apply of_requires_true $h
  step* <;> contract_arith))

local macro "check_contract" : tactic => `(tactic|(
  rw [eq_ok_iff]
  step* <;> contract_arith))

-- The backend theorem supplies the implementation result. The Rust precondition
-- discharges its hypotheses, and the result discharges the Rust postcondition.
local macro "use_backend " spec:term : tactic => `(tactic|(
  intro h
  step with $spec <;> first | check_contract | read_contract h))

/-! ### Field operations -/

theorem fn_pre_implies_post_field_FieldElement51_reduce (limbs) :
    contract field.FieldElement51.reduce limbs := by
  use_backend field.FieldElement51.reduce_spec

theorem fn_pre_implies_post_field_MulShared0FieldElement51SharedAFieldElement51FieldElement51_mul_m (x y) :
    contract field.MulShared0FieldElement51SharedAFieldElement51FieldElement51.mul.m x y := by
  use_backend field.MulShared0FieldElement51SharedAFieldElement51FieldElement51.mul.m_spec

theorem fn_pre_implies_post_field_FieldElement51_to_bytes (self) :
    contract field.FieldElement51.to_bytes self := by
  use_backend field.FieldElement51.to_bytes_spec

theorem fn_pre_implies_post_field_square_limbs_m (x y) : contract field.square_limbs.m x y :=
  fn_pre_implies_post_field_MulShared0FieldElement51SharedAFieldElement51FieldElement51_mul_m x y

theorem fn_pre_implies_post_field_FieldElement51_pow2k (self k) :
    contract field.FieldElement51.pow2k self k := by
  use_backend field.FieldElement51.pow2k_spec

theorem fn_pre_implies_post_field_FieldElement51_square (self) :
    contract field.FieldElement51.square self := by
  use_backend field.FieldElement51.square_spec

theorem fn_pre_implies_post_field_FieldElement51_square2 (self) :
    contract field.FieldElement51.square2 self := by
  use_backend field.FieldElement51.square2_spec

theorem fn_pre_implies_post_field_square_limbs (a) : contract field.square_limbs a := by
  use_backend field.square_limbs_spec

theorem fn_pre_implies_post_specs_field_from_limbs (input) : contract specs.field.from_limbs input := by
  unfold specs.field.from_limbs
  intro _
  step with field.FieldElement51.from_limbs_spec as ⟨r, hr⟩
  subst r
  check_contract

theorem fn_pre_implies_post_specs_field_from_bytes (input) : contract specs.field.from_bytes input := by
  unfold specs.field.from_bytes
  use_backend field.FieldElement51.from_bytes_spec

theorem fn_pre_implies_post_specs_field_add (a b) : contract specs.field.add a b := by
  unfold specs.field.add
  use_backend Shared0FieldElement51.Insts.CoreOpsArithAddSharedAFieldElement51FieldElement51.add_spec

theorem fn_pre_implies_post_specs_field_sub (a b) : contract specs.field.sub a b := by
  unfold specs.field.sub
  use_backend Shared0FieldElement51.Insts.CoreOpsArithSubSharedAFieldElement51FieldElement51.sub_spec

theorem fn_pre_implies_post_specs_field_mul (a b) : contract specs.field.mul a b := by
  unfold specs.field.mul
  use_backend Shared0FieldElement51.Insts.CoreOpsArithMulSharedAFieldElement51FieldElement51.mul_spec

theorem fn_pre_implies_post_specs_field_add_assign (a b) : contract specs.field.add_assign a b := by
  unfold specs.field.add_assign
  use_backend field.FieldElement51.Insts.CoreOpsArithAddAssignSharedAFieldElement51.add_assign_spec

theorem fn_pre_implies_post_specs_field_sub_assign (a b) : contract specs.field.sub_assign a b := by
  unfold specs.field.sub_assign
  use_backend field.FieldElement51.Insts.CoreOpsArithSubAssignSharedAFieldElement51.sub_assign_spec

theorem fn_pre_implies_post_specs_field_mul_assign (a b) : contract specs.field.mul_assign a b := by
  unfold specs.field.mul_assign
  use_backend field.FieldElement51.Insts.CoreOpsArithMulAssignSharedAFieldElement51.mul_assign_spec

theorem fn_pre_implies_post_specs_field_neg (a) : contract specs.field.neg a := by
  unfold specs.field.neg
  use_backend Shared0FieldElement51.Insts.CoreOpsArithNegFieldElement51.neg_spec

theorem fn_pre_implies_post_specs_field_negate (a) : contract specs.field.negate a := by
  unfold specs.field.negate
  use_backend field.FieldElement51.negate_spec

theorem fn_pre_implies_post_specs_field_zero : contract specs.field.zero := by
  unfold specs.field.zero
  use_backend field.FieldElement51.ZERO_spec

theorem fn_pre_implies_post_specs_field_one : contract specs.field.one := by
  unfold specs.field.one
  use_backend field.FieldElement51.ONE_spec

theorem fn_pre_implies_post_specs_field_minus_one : contract specs.field.minus_one := by
  unfold specs.field.minus_one
  use_backend field.FieldElement51.MINUS_ONE_spec

/-! ### Scalar operations -/

theorem fn_pre_implies_post_scalar_m (x y) : contract scalar.m x y :=
  fn_pre_implies_post_field_MulShared0FieldElement51SharedAFieldElement51FieldElement51_mul_m x y

theorem fn_pre_implies_post_scalar_Scalar52_from_bytes (bytes) :
    contract scalar.Scalar52.from_bytes bytes := by
  use_backend scalar.Scalar52.from_bytes_spec

theorem fn_pre_implies_post_scalar_Scalar52_from_bytes_wide (bytes) :
    contract scalar.Scalar52.from_bytes_wide bytes := by
  use_backend scalar.Scalar52.from_bytes_wide_spec

theorem fn_pre_implies_post_scalar_Scalar52_to_bytes (self) : contract scalar.Scalar52.to_bytes self := by
  use_backend scalar.Scalar52.to_bytes_spec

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

theorem fn_pre_implies_post_scalar_Scalar52_mul (a b) : contract scalar.Scalar52.mul a b := by
  use_backend scalar.Scalar52.mul_spec

theorem fn_pre_implies_post_scalar_Scalar52_montgomery_mul (a b) :
    contract scalar.Scalar52.montgomery_mul a b := by
  use_backend scalar.Scalar52.montgomery_mul_spec

theorem fn_pre_implies_post_scalar_Scalar52_square (self) : contract scalar.Scalar52.square self := by
  use_backend scalar.Scalar52.square_spec

theorem fn_pre_implies_post_scalar_Scalar52_montgomery_square (self) :
    contract scalar.Scalar52.montgomery_square self := by
  use_backend scalar.Scalar52.montgomery_square_spec

theorem fn_pre_implies_post_scalar_Scalar52_as_montgomery (self) :
    contract scalar.Scalar52.as_montgomery self := by
  use_backend scalar.Scalar52.as_montgomery_spec

theorem fn_pre_implies_post_scalar_Scalar52_from_montgomery (self) :
    contract scalar.Scalar52.from_montgomery self := by
  use_backend scalar.Scalar52.from_montgomery_spec

theorem fn_pre_implies_post_scalar_Scalar52_montgomery_reduce_part1 (sum) :
    contract scalar.Scalar52.montgomery_reduce.part1 sum := by
  intro h
  have hsum : sum.val + 2 ^ 104 ≤ 2 ^ 128 := by read_contract h
  step with scalar.Scalar52.montgomery_reduce.part1_spec as ⟨result, hcarry, hword⟩
  obtain ⟨carry, word⟩ := result
  check_contract

theorem fn_pre_implies_post_scalar_Scalar52_montgomery_reduce_part2 (sum) :
    contract scalar.Scalar52.montgomery_reduce.part2 sum := by
  intro _
  step with scalar.Scalar52.montgomery_reduce.part2_spec as ⟨result, hcarry, hword⟩
  obtain ⟨carry, word⟩ := result
  check_contract

/-! ### Adapters -/

theorem fn_pre_implies_post_specs_scalar_shr1_assign (a) : contract specs.scalar.shr1_assign a := by
  intro h
  have ha_limbs : a.LimbsLt 52 := by read_contract h
  unfold specs.scalar.shr1_assign
  step with scalar.Scalar52.shr1_assign_spec as ⟨result, hvalue, hcarry, hbound⟩
  obtain ⟨carry, r⟩ := result
  check_contract

theorem fn_pre_implies_post_specs_scalar_index (a index) : contract specs.scalar.index a index := by
  unfold specs.scalar.index
  intro h
  have hi : index.val < 5 := by read_contract h
  step with scalar.Scalar52.Insts.CoreOpsIndexIndexUsizeU64.index_spec
  check_contract

theorem fn_pre_implies_post_specs_scalar_index_mut (a index new) :
    contract specs.scalar.index_mut a index new := by
  intro h
  have hindex : index.val < 5 := by read_contract h
  unfold specs.scalar.index_mut
  step with scalar.Scalar52.Insts.CoreOpsIndexIndexMutUsizeU64.index_mut_spec
  simp only [*]
  check_contract

theorem fn_pre_implies_post_specs_scalar_zero : contract specs.scalar.zero := by
  intro _
  unfold specs.scalar.zero
  obtain ⟨hv, hb⟩ := scalar.Scalar52.ZERO_spec
  simp only [Std.WP.spec_ok]
  check_contract

attribute [local step_simps] specs.field.same

local macro "check_choice" : tactic => `(tactic|(
  rw [eq_ok_iff]
  step*
  all_goals try simp_all
  all_goals step* <;> contract_arith))

theorem fn_pre_implies_post_specs_field_conditional_select (a b choice) :
    contract specs.field.conditional_select a b choice := by
  intro h
  have hchoice : choice.IsValid := by read_contract h
  unfold specs.field.conditional_select
  step with field.FieldElement51.Insts.SubtleConditionallySelectable.conditional_select_spec as ⟨r, hzero, hone⟩
  rcases hchoice with hc | hc <;> check_choice

theorem fn_pre_implies_post_specs_field_conditional_assign (a b choice) :
    contract specs.field.conditional_assign a b choice := by
  intro h
  have hchoice : choice.IsValid := by read_contract h
  unfold specs.field.conditional_assign
  step with field.FieldElement51.Insts.SubtleConditionallySelectable.conditional_assign_spec as ⟨r, hzero, hone⟩
  rcases hchoice with hc | hc <;> check_choice

theorem fn_pre_implies_post_specs_field_conditional_swap (a b choice) :
    contract specs.field.conditional_swap a b choice := by
  intro h
  have hchoice : choice.IsValid := by read_contract h
  unfold specs.field.conditional_swap
  step with field.FieldElement51.Insts.SubtleConditionallySelectable.conditional_swap_spec as ⟨result, hzero, hone⟩
  obtain ⟨r, s⟩ := result
  rcases hchoice with hc | hc <;> check_choice

theorem fn_pre_implies_post_specs_field_conditional_negate (a choice) :
    contract specs.field.conditional_negate a choice := by
  intro h
  obtain ⟨ha_limbs, hchoice⟩ : field.FieldElement51.LimbsLt 54 a ∧ choice.IsValid := by read_contract h
  unfold specs.field.conditional_negate
  step with field.FieldElement51.conditional_negate_spec as ⟨r, hzero, hone⟩
  rcases hchoice with hc | hc <;> check_choice

theorem fn_pre_implies_post_specs_scalar_conditional_add_l (a condition) :
    contract specs.scalar.conditional_add_l a condition := by
  intro h
  obtain ⟨ha_limbs, hchoice⟩ : a.LimbsLt 52 ∧ condition.IsValid := by read_contract h
  unfold specs.scalar.conditional_add_l
  step with scalar.Scalar52.conditional_add_l_spec as ⟨result, hzero, hone, hbound⟩
  obtain ⟨carry, r⟩ := result
  rcases hchoice with hc | hc
  · specialize hzero hc
    check_choice
  · specialize hone hc
    rw [eq_ok_iff]
    step as ⟨byte, hbyte⟩
    simp only [hbyte, hc, show (1#u8) ≠ 0#u8 by decide, ite_false]
    step*
    dsimp only at hone hbound
    simp only [scalar.Scalar52.asNat_def, asNat_eq_limbValue] at hone
    simp only [*, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq]
    rw [← Int.natCast_add, ← Int.ofNat_tmod]
    simpa only [Array.val_to_slice, Array.length_eq, Int.natCast_inj, scalar.Scalar52.LimbsLt,
      Array.getElem!_Nat_eq] using And.intro hone hbound
