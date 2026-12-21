import Obligations
import Proofs.Constants
import Proofs.Field
import Proofs.Scalar

/-- All the Rust contracts in `e04` hold. -/
theorem verified : Obligations := {
  fn_pre_implies_post_field_FieldElement51_reduce,
  fn_pre_implies_post_field_mul_m,
  fn_pre_implies_post_field_FieldElement51_to_bytes,
  fn_pre_implies_post_field_FieldElement51_pow2k,
  fn_pre_implies_post_field_FieldElement51_square,
  fn_pre_implies_post_field_FieldElement51_square2,
  fn_pre_implies_post_field_square_limbs_m,
  fn_pre_implies_post_field_square_limbs,
  fn_pre_implies_post_scalar_m,
  fn_pre_implies_post_scalar_Scalar52_from_bytes,
  fn_pre_implies_post_scalar_Scalar52_from_bytes_wide,
  fn_pre_implies_post_scalar_Scalar52_to_bytes,
  fn_pre_implies_post_scalar_Scalar52_add,
  fn_pre_implies_post_scalar_Scalar52_sub,
  fn_pre_implies_post_scalar_Scalar52_mul_internal,
  fn_pre_implies_post_scalar_Scalar52_square_internal,
  fn_pre_implies_post_scalar_Scalar52_montgomery_reduce,
  fn_pre_implies_post_scalar_Scalar52_mul,
  fn_pre_implies_post_scalar_Scalar52_square,
  fn_pre_implies_post_scalar_Scalar52_montgomery_mul,
  fn_pre_implies_post_scalar_Scalar52_montgomery_square,
  fn_pre_implies_post_scalar_Scalar52_as_montgomery,
  fn_pre_implies_post_scalar_Scalar52_from_montgomery,
  fn_pre_implies_post_scalar_Scalar52_montgomery_reduce_part2,
  fn_pre_implies_post_scalar_Scalar52_montgomery_reduce_part1,
  fn_pre_implies_post_field_from_limbs,
  fn_pre_implies_post_field_load8_at,
  fn_pre_implies_post_field_from_bytes,
  fn_pre_implies_post_field_add,
  fn_pre_implies_post_field_add_assign,
  fn_pre_implies_post_field_sub,
  fn_pre_implies_post_field_sub_assign,
  fn_pre_implies_post_field_mul,
  fn_pre_implies_post_field_mul_assign,
  fn_pre_implies_post_field_neg,
  fn_pre_implies_post_field_FieldElement51_negate,
  fn_pre_implies_post_field_sixteen_p,
  fn_pre_implies_post_constants_order,
  fn_pre_implies_post_constants_lfactor,
  fn_pre_implies_post_constants_r,
  fn_pre_implies_post_constants_rr,
  fn_pre_implies_post_field_zero,
  fn_pre_implies_post_field_one,
  fn_pre_implies_post_field_minus_one,
  fn_pre_implies_post_scalar_Scalar52_shr1_assign,
  fn_pre_implies_post_scalar_Scalar52_conditional_add_l,
  fn_pre_implies_post_scalar_zero,
  fn_pre_implies_post_scalar_index,
  fn_pre_implies_post_scalar_index_mut
}

open e04

-- The type of Anodized.logic references the full external integer interface,
-- so Lean reports all its declarations even for this multiplication spec.
/-- info: 'fn_pre_implies_post_field_mul_m' depends on axioms: [propext,
 Anodized.logic,
 Classical.choice,
 Quot.sound,
 anodized_logic.arithmetic.int,
 anodized_logic.arithmetic.nat,
 I32.Insts.Anodized_logicArithmeticIntOperand.as_int,
 I32.Insts.CoreOpsArithMulintint.mul,
 U128.Insts.Anodized_logicArithmeticIntOperand.as_int,
 U32.Insts.Anodized_logicArithmeticNatOperand.as_nat,
 U64.Insts.CoreOpsArithMulintint.mul,
 anodized_logic.arithmetic.int_methods.int.pow,
 anodized_logic.arithmetic.int.Insts.Anodized_logicArithmeticIntOperand.as_int,
 anodized_logic.arithmetic.int.Insts.CoreCloneClone.clone,
 anodized_logic.arithmetic.int.Insts.CoreCmpPartialEqint.eq,
 anodized_logic.arithmetic.int.Insts.CoreCmpPartialOrdint.partial_cmp,
 anodized_logic.arithmetic.int.Insts.CoreConvertFromI32.from,
 anodized_logic.arithmetic.int.Insts.CoreConvertFromU128.from,
 anodized_logic.arithmetic.int.Insts.CoreConvertFromU64.from,
 anodized_logic.arithmetic.int.Insts.CoreConvertFromU8.from,
 anodized_logic.arithmetic.int.Insts.CoreOpsArithAddRint.add,
 anodized_logic.arithmetic.int.Insts.CoreOpsArithMulAssign.mul_assign,
 anodized_logic.arithmetic.int.Insts.CoreOpsArithMulRint.mul,
 anodized_logic.arithmetic.int.Insts.CoreOpsArithRemRint.rem,
 anodized_logic.arithmetic.int.Insts.CoreOpsArithSubRint.sub] -/
#guard_msgs in
#print axioms fn_pre_implies_post_field_mul_m

-- The reverse range in the shift loop uses Aeneas's default Iterator.rev.
/-- info: 'e04.scalar.Scalar52.shr1_assign' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms e04.scalar.Scalar52.shr1_assign

/-- info: 'e04.scalar.Scalar52.shr1_assign_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms e04.scalar.Scalar52.shr1_assign_loop_spec
