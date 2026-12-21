import Proofs

/-!
Proof obligations for every explicit Anodized function spec in e04.
Each proposition uses the extracted precondition, implementation, and postcondition,
following the statements checked with `recall` in e01–e03.

Each `recall` requires an existing theorem with exactly the stated spec.
`Proofs.lean` supplies the field, scalar, and adapter proofs.

Aeneas declares the external integer operations. `AnodizedIntModel` states their laws.

Field operators delegate to specified functions. In-place methods capture the original receiver.
The constant accessors carry their specs next to the constants in `field`, `scalar`, and `constants`.
The constructors and indexing traits have adjacent value-returning adapters.
-/

open Aeneas Std.Result
open e04

/-- The extracted precondition implies the postcondition for `e04.field.FieldElement51.reduce`. -/
recall fn_pre_implies_post_field_FieldElement51_reduce :
  ∀ (limbs : Aeneas.Std.Array Std.U64 5#usize),
    field.FieldElement51.__anodized_fn_requires_reduce limbs = ok true →
    field.FieldElement51.reduce limbs ⦃ result =>
      field.FieldElement51.__anodized_fn_ensures_reduce limbs limbs result = ok true ⦄

/-- The extracted precondition implies the postcondition for `e04.field.mul.m`. -/
recall fn_pre_implies_post_field_mul_m :
  ∀ (x : Std.U64) (y : Std.U64),
    field.mul.__anodized_fn_requires_m x y = ok true →
    field.mul.m x y ⦃ result =>
      field.mul.__anodized_fn_ensures_m x y (x, y) result = ok true ⦄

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

/-- The extracted precondition implies the postcondition for `e04.field.FieldElement51.to_bytes`. -/
recall fn_pre_implies_post_field_FieldElement51_to_bytes :
  ∀ (self : field.FieldElement51),
    field.FieldElement51.__anodized_fn_requires_to_bytes self = ok true →
    field.FieldElement51.to_bytes self ⦃ result =>
      field.FieldElement51.__anodized_fn_ensures_to_bytes self self result = ok true ⦄

/-- The extracted precondition implies the postcondition for `e04.field.FieldElement51.pow2k`. -/
recall fn_pre_implies_post_field_FieldElement51_pow2k :
  ∀ (self : field.FieldElement51) (k : Std.U32),
    field.FieldElement51.__anodized_fn_requires_pow2k self k = ok true →
    field.FieldElement51.pow2k self k ⦃ result =>
      field.FieldElement51.__anodized_fn_ensures_pow2k self k (self, k) result = ok true ⦄

/-- The extracted precondition implies the postcondition for `e04.field.FieldElement51.square`. -/
recall fn_pre_implies_post_field_FieldElement51_square :
  ∀ (self : field.FieldElement51),
    field.FieldElement51.__anodized_fn_requires_square self = ok true →
    field.FieldElement51.square self ⦃ result =>
      field.FieldElement51.__anodized_fn_ensures_square self self result = ok true ⦄

/-- The extracted precondition implies the postcondition for `e04.field.FieldElement51.square2`. -/
recall fn_pre_implies_post_field_FieldElement51_square2 :
  ∀ (self : field.FieldElement51),
    field.FieldElement51.__anodized_fn_requires_square2 self = ok true →
    field.FieldElement51.square2 self ⦃ result =>
      field.FieldElement51.__anodized_fn_ensures_square2 self self result = ok true ⦄

/-- The extracted precondition implies the postcondition for `e04.field.square_limbs.m`. -/
recall fn_pre_implies_post_field_square_limbs_m :
  ∀ (x : Std.U64) (y : Std.U64),
    field.square_limbs.__anodized_fn_requires_m x y = ok true →
    field.square_limbs.m x y ⦃ result =>
      field.square_limbs.__anodized_fn_ensures_m x y (x, y) result = ok true ⦄

/-- The extracted precondition implies the postcondition for `e04.field.square_limbs`. -/
recall fn_pre_implies_post_field_square_limbs :
  ∀ (a : Aeneas.Std.Array Std.U64 5#usize),
    field.__anodized_fn_requires_square_limbs a = ok true →
    field.square_limbs a ⦃ result =>
      field.__anodized_fn_ensures_square_limbs a a result = ok true ⦄

/-- The extracted precondition implies the postcondition for `e04.scalar.m`. -/
recall fn_pre_implies_post_scalar_m :
  ∀ (x : Std.U64) (y : Std.U64),
    scalar.__anodized_fn_requires_m x y = ok true →
    scalar.m x y ⦃ result =>
      scalar.__anodized_fn_ensures_m x y (x, y) result = ok true ⦄

/-- The extracted precondition implies the postcondition for `e04.scalar.Scalar52.from_bytes`. -/
recall fn_pre_implies_post_scalar_Scalar52_from_bytes :
  ∀ (bytes : Aeneas.Std.Array Std.U8 32#usize),
    scalar.Scalar52.__anodized_fn_requires_from_bytes bytes = ok true →
    scalar.Scalar52.from_bytes bytes ⦃ result =>
      scalar.Scalar52.__anodized_fn_ensures_from_bytes bytes bytes result = ok true ⦄

/-- The extracted precondition implies the postcondition for `e04.scalar.Scalar52.from_bytes_wide`. -/
recall fn_pre_implies_post_scalar_Scalar52_from_bytes_wide :
  ∀ (bytes : Aeneas.Std.Array Std.U8 64#usize),
    scalar.Scalar52.__anodized_fn_requires_from_bytes_wide bytes = ok true →
    scalar.Scalar52.from_bytes_wide bytes ⦃ result =>
      scalar.Scalar52.__anodized_fn_ensures_from_bytes_wide bytes bytes result = ok true ⦄

/-- The extracted precondition implies the postcondition for `e04.scalar.Scalar52.to_bytes`. -/
recall fn_pre_implies_post_scalar_Scalar52_to_bytes :
  ∀ (self : scalar.Scalar52),
    scalar.Scalar52.__anodized_fn_requires_to_bytes self = ok true →
    scalar.Scalar52.to_bytes self ⦃ result =>
      scalar.Scalar52.__anodized_fn_ensures_to_bytes self self result = ok true ⦄

/-- The extracted precondition implies the postcondition for `e04.scalar.Scalar52.add`. -/
recall fn_pre_implies_post_scalar_Scalar52_add :
  ∀ (a : scalar.Scalar52) (b : scalar.Scalar52),
    scalar.Scalar52.__anodized_fn_requires_add a b = ok true →
    scalar.Scalar52.add a b ⦃ result =>
      scalar.Scalar52.__anodized_fn_ensures_add a b (a, b) result = ok true ⦄

/-- The extracted precondition implies the postcondition for `e04.scalar.Scalar52.sub`. -/
recall fn_pre_implies_post_scalar_Scalar52_sub :
  ∀ (a : scalar.Scalar52) (b : scalar.Scalar52),
    scalar.Scalar52.__anodized_fn_requires_sub a b = ok true →
    scalar.Scalar52.sub a b ⦃ result =>
      scalar.Scalar52.__anodized_fn_ensures_sub a b (a, b) result = ok true ⦄

/-- The extracted precondition implies the postcondition for `e04.scalar.Scalar52.mul_internal`. -/
recall fn_pre_implies_post_scalar_Scalar52_mul_internal :
  ∀ (a : scalar.Scalar52) (b : scalar.Scalar52),
    scalar.Scalar52.__anodized_fn_requires_mul_internal a b = ok true →
    scalar.Scalar52.mul_internal a b ⦃ result =>
      scalar.Scalar52.__anodized_fn_ensures_mul_internal a b (a, b) result = ok true ⦄

/-- The extracted precondition implies the postcondition for `e04.scalar.Scalar52.square_internal`. -/
recall fn_pre_implies_post_scalar_Scalar52_square_internal :
  ∀ (a : scalar.Scalar52),
    scalar.Scalar52.__anodized_fn_requires_square_internal a = ok true →
    scalar.Scalar52.square_internal a ⦃ result =>
      scalar.Scalar52.__anodized_fn_ensures_square_internal a a result = ok true ⦄

/-- The extracted precondition implies the postcondition for `e04.scalar.Scalar52.montgomery_reduce`. -/
recall fn_pre_implies_post_scalar_Scalar52_montgomery_reduce :
  ∀ (limbs : Aeneas.Std.Array Std.U128 9#usize),
    scalar.Scalar52.__anodized_fn_requires_montgomery_reduce limbs = ok true →
    scalar.Scalar52.montgomery_reduce limbs ⦃ result =>
      scalar.Scalar52.__anodized_fn_ensures_montgomery_reduce limbs limbs result = ok true ⦄

/-- The extracted precondition implies the postcondition for `e04.scalar.Scalar52.mul`. -/
recall fn_pre_implies_post_scalar_Scalar52_mul :
  ∀ (a : scalar.Scalar52) (b : scalar.Scalar52),
    scalar.Scalar52.__anodized_fn_requires_mul a b = ok true →
    scalar.Scalar52.mul a b ⦃ result =>
      scalar.Scalar52.__anodized_fn_ensures_mul a b (a, b) result = ok true ⦄

/-- The extracted precondition implies the postcondition for `e04.scalar.Scalar52.square`. -/
recall fn_pre_implies_post_scalar_Scalar52_square :
  ∀ (self : scalar.Scalar52),
    scalar.Scalar52.__anodized_fn_requires_square self = ok true →
    scalar.Scalar52.square self ⦃ result =>
      scalar.Scalar52.__anodized_fn_ensures_square self self result = ok true ⦄

/-- The extracted precondition implies the postcondition for `e04.scalar.Scalar52.montgomery_mul`. -/
recall fn_pre_implies_post_scalar_Scalar52_montgomery_mul :
  ∀ (a : scalar.Scalar52) (b : scalar.Scalar52),
    scalar.Scalar52.__anodized_fn_requires_montgomery_mul a b = ok true →
    scalar.Scalar52.montgomery_mul a b ⦃ result =>
      scalar.Scalar52.__anodized_fn_ensures_montgomery_mul a b (a, b) result = ok true ⦄

/-- The extracted precondition implies the postcondition for `e04.scalar.Scalar52.montgomery_square`. -/
recall fn_pre_implies_post_scalar_Scalar52_montgomery_square :
  ∀ (self : scalar.Scalar52),
    scalar.Scalar52.__anodized_fn_requires_montgomery_square self = ok true →
    scalar.Scalar52.montgomery_square self ⦃ result =>
      scalar.Scalar52.__anodized_fn_ensures_montgomery_square self self result = ok true ⦄

/-- The extracted precondition implies the postcondition for `e04.scalar.Scalar52.as_montgomery`. -/
recall fn_pre_implies_post_scalar_Scalar52_as_montgomery :
  ∀ (self : scalar.Scalar52),
    scalar.Scalar52.__anodized_fn_requires_as_montgomery self = ok true →
    scalar.Scalar52.as_montgomery self ⦃ result =>
      scalar.Scalar52.__anodized_fn_ensures_as_montgomery self self result = ok true ⦄

/-- The extracted precondition implies the postcondition for `e04.scalar.Scalar52.from_montgomery`. -/
recall fn_pre_implies_post_scalar_Scalar52_from_montgomery :
  ∀ (self : scalar.Scalar52),
    scalar.Scalar52.__anodized_fn_requires_from_montgomery self = ok true →
    scalar.Scalar52.from_montgomery self ⦃ result =>
      scalar.Scalar52.__anodized_fn_ensures_from_montgomery self self result = ok true ⦄

/-- The extracted precondition implies the postcondition for `e04.scalar.Scalar52.montgomery_reduce.part2`. -/
recall fn_pre_implies_post_scalar_Scalar52_montgomery_reduce_part2 :
  ∀ (sum : Std.U128),
    scalar.Scalar52.montgomery_reduce.__anodized_fn_requires_part2 sum = ok true →
    scalar.Scalar52.montgomery_reduce.part2 sum ⦃ result =>
      scalar.Scalar52.montgomery_reduce.__anodized_fn_ensures_part2 sum sum result = ok true ⦄

/-- The extracted precondition implies the postcondition for `e04.scalar.Scalar52.montgomery_reduce.part1`. -/
recall fn_pre_implies_post_scalar_Scalar52_montgomery_reduce_part1 :
  ∀ (sum : Std.U128),
    scalar.Scalar52.montgomery_reduce.__anodized_fn_requires_part1 sum = ok true →
    scalar.Scalar52.montgomery_reduce.part1 sum ⦃ result =>
      scalar.Scalar52.montgomery_reduce.__anodized_fn_ensures_part1 sum sum result = ok true ⦄

/-- The extracted precondition implies the postcondition for `e04.field.from_limbs`. -/
recall fn_pre_implies_post_field_from_limbs :
  ∀ (input : Aeneas.Std.Array Std.U64 5#usize),
    field.__anodized_fn_requires_from_limbs input = ok true →
    field.from_limbs input ⦃ result =>
      field.__anodized_fn_ensures_from_limbs input input result = ok true ⦄

/-- The extracted precondition implies the postcondition for `e04.field.load8_at`. -/
recall fn_pre_implies_post_field_load8_at :
  ∀ (input : Aeneas.Std.Slice Std.U8) (i : Std.Usize),
    field.__anodized_fn_requires_load8_at input i = ok true →
    field.load8_at input i ⦃ result =>
      field.__anodized_fn_ensures_load8_at input i (input, i) result = ok true ⦄

/-- The extracted precondition implies the postcondition for `e04.field.from_bytes`. -/
recall fn_pre_implies_post_field_from_bytes :
  ∀ (input : Aeneas.Std.Array Std.U8 32#usize),
    field.__anodized_fn_requires_from_bytes input = ok true →
    field.from_bytes input ⦃ result =>
      field.__anodized_fn_ensures_from_bytes input input result = ok true ⦄

/-- The extracted precondition implies the postcondition for `e04.field.add`. -/
recall fn_pre_implies_post_field_add :
  ∀ (a : field.FieldElement51) (b : field.FieldElement51),
    field.__anodized_fn_requires_add a b = ok true →
    field.add a b ⦃ result =>
      field.__anodized_fn_ensures_add a b (a, b) result = ok true ⦄

/-- The extracted precondition implies the postcondition for `e04.field.add_assign`. -/
recall fn_pre_implies_post_field_add_assign :
  ∀ (a : field.FieldElement51) (b : field.FieldElement51),
    field.__anodized_fn_requires_add_assign a b = ok (true, a) →
    field.add_assign a b ⦃ a' =>
      field.__anodized_fn_ensures_add_assign a' b (a, b) () = ok (true, a', a) ⦄

/-- The extracted precondition implies the postcondition for `e04.field.sub`. -/
recall fn_pre_implies_post_field_sub :
  ∀ (a : field.FieldElement51) (b : field.FieldElement51),
    field.__anodized_fn_requires_sub a b = ok true →
    field.sub a b ⦃ result =>
      field.__anodized_fn_ensures_sub a b (a, b) result = ok true ⦄

/-- The extracted precondition implies the postcondition for `e04.field.sub_assign`. -/
recall fn_pre_implies_post_field_sub_assign :
  ∀ (a : field.FieldElement51) (b : field.FieldElement51),
    field.__anodized_fn_requires_sub_assign a b = ok (true, a) →
    field.sub_assign a b ⦃ a' =>
      field.__anodized_fn_ensures_sub_assign a' b (a, b) () = ok (true, a', a) ⦄

/-- The extracted precondition implies the postcondition for `e04.field.mul`. -/
recall fn_pre_implies_post_field_mul :
  ∀ (a : field.FieldElement51) (b : field.FieldElement51),
    field.__anodized_fn_requires_mul a b = ok true →
    field.mul a b ⦃ result =>
      field.__anodized_fn_ensures_mul a b (a, b) result = ok true ⦄

/-- The extracted precondition implies the postcondition for `e04.field.mul_assign`. -/
recall fn_pre_implies_post_field_mul_assign :
  ∀ (a : field.FieldElement51) (b : field.FieldElement51),
    field.__anodized_fn_requires_mul_assign a b = ok (true, a) →
    field.mul_assign a b ⦃ a' =>
      field.__anodized_fn_ensures_mul_assign a' b (a, b) () = ok (true, a', a) ⦄

/-- The extracted precondition implies the postcondition for `e04.field.neg`. -/
recall fn_pre_implies_post_field_neg :
  ∀ (a : field.FieldElement51),
    field.__anodized_fn_requires_neg a = ok true →
    field.neg a ⦃ result =>
      field.__anodized_fn_ensures_neg a a result = ok true ⦄

/-- The extracted precondition implies the postcondition for `e04.field.FieldElement51.negate`. -/
recall fn_pre_implies_post_field_FieldElement51_negate :
  ∀ (self : field.FieldElement51),
    field.FieldElement51.__anodized_fn_requires_negate self = ok (true, self) →
    field.FieldElement51.negate self ⦃ self' =>
      field.FieldElement51.__anodized_fn_ensures_negate self' self () = ok (true, self', self) ⦄

/-- The extracted precondition implies the postcondition for `e04.field.sixteen_p`. -/
recall fn_pre_implies_post_field_sixteen_p :
  field.__anodized_fn_requires_sixteen_p = ok true →
    field.sixteen_p ⦃ result =>
      field.__anodized_fn_ensures_sixteen_p () result = ok true ⦄

/-- The extracted precondition implies the postcondition for `e04.constants.order`. -/
recall fn_pre_implies_post_constants_order :
  constants.__anodized_fn_requires_order = ok true →
    constants.order ⦃ result =>
      constants.__anodized_fn_ensures_order () result = ok true ⦄

/-- The extracted precondition implies the postcondition for `e04.constants.lfactor`. -/
recall fn_pre_implies_post_constants_lfactor :
  constants.__anodized_fn_requires_lfactor = ok true →
    constants.lfactor ⦃ result =>
      constants.__anodized_fn_ensures_lfactor () result = ok true ⦄

/-- The extracted precondition implies the postcondition for `e04.constants.r`. -/
recall fn_pre_implies_post_constants_r :
  constants.__anodized_fn_requires_r = ok true →
    constants.r ⦃ result =>
      constants.__anodized_fn_ensures_r () result = ok true ⦄

/-- The extracted precondition implies the postcondition for `e04.constants.rr`. -/
recall fn_pre_implies_post_constants_rr :
  constants.__anodized_fn_requires_rr = ok true →
    constants.rr ⦃ result =>
      constants.__anodized_fn_ensures_rr () result = ok true ⦄

/-- The extracted precondition implies the postcondition for `e04.field.zero`. -/
recall fn_pre_implies_post_field_zero :
  field.__anodized_fn_requires_zero = ok true →
    field.zero ⦃ result =>
      field.__anodized_fn_ensures_zero () result = ok true ⦄

/-- The extracted precondition implies the postcondition for `e04.field.one`. -/
recall fn_pre_implies_post_field_one :
  field.__anodized_fn_requires_one = ok true →
    field.one ⦃ result =>
      field.__anodized_fn_ensures_one () result = ok true ⦄

/-- The extracted precondition implies the postcondition for `e04.field.minus_one`. -/
recall fn_pre_implies_post_field_minus_one :
  field.__anodized_fn_requires_minus_one = ok true →
    field.minus_one ⦃ result =>
      field.__anodized_fn_ensures_minus_one () result = ok true ⦄

/-- The extracted precondition implies the postcondition for `e04.scalar.Scalar52.shr1_assign`. -/
recall fn_pre_implies_post_scalar_Scalar52_shr1_assign :
  ∀ (self : scalar.Scalar52),
    scalar.Scalar52.__anodized_fn_requires_shr1_assign self = ok (true, self) →
    scalar.Scalar52.shr1_assign self ⦃ (carry : Std.U64) (self' : scalar.Scalar52) =>
      scalar.Scalar52.__anodized_fn_ensures_shr1_assign self' self carry = ok (true, self', self) ⦄

-- The reverse range in the shift loop uses Aeneas's default Iterator.rev.
/-- info: 'e04.scalar.Scalar52.shr1_assign' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms e04.scalar.Scalar52.shr1_assign

/-- info: 'e04.scalar.Scalar52.shr1_assign_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms e04.scalar.Scalar52.shr1_assign_loop_spec

/-- The extracted precondition implies the postcondition for `e04.scalar.Scalar52.conditional_add_l`. -/
recall fn_pre_implies_post_scalar_Scalar52_conditional_add_l :
  ∀ (self : scalar.Scalar52) (condition : Bool),
    scalar.Scalar52.__anodized_fn_requires_conditional_add_l self condition = ok (true, self) →
    scalar.Scalar52.conditional_add_l self condition ⦃ (carry : Std.U64) (self' : scalar.Scalar52) =>
      scalar.Scalar52.__anodized_fn_ensures_conditional_add_l self' condition (self, condition) carry =
        ok (true, self', self) ⦄

/-- The extracted precondition implies the postcondition for `e04.scalar.zero`. -/
recall fn_pre_implies_post_scalar_zero :
  scalar.__anodized_fn_requires_zero = ok true →
    scalar.zero ⦃ result =>
      scalar.__anodized_fn_ensures_zero () result = ok true ⦄

/-- The extracted precondition implies the postcondition for `e04.scalar.index`. -/
recall fn_pre_implies_post_scalar_index :
  ∀ (a : scalar.Scalar52) (index : Std.Usize),
    scalar.__anodized_fn_requires_index a index = ok true →
    scalar.index a index ⦃ result =>
      scalar.__anodized_fn_ensures_index a index (a, index) result = ok true ⦄

/-- The extracted precondition implies the postcondition for `e04.scalar.index_mut`. -/
recall fn_pre_implies_post_scalar_index_mut :
  ∀ (a : scalar.Scalar52) (index : Std.Usize) (new : Std.U64),
    scalar.__anodized_fn_requires_index_mut a index new = ok true →
    scalar.index_mut a index new ⦃ result =>
      scalar.__anodized_fn_ensures_index_mut a index new (a, index, new) result = ok true ⦄
