import Proofs

/-!
Proof obligations for every explicit Anodized function specification in e04.
Each proposition uses the extracted precondition, implementation, and postcondition,
following the statements checked with `recall` in e01–e03.

Each `recall` requires an existing theorem with exactly the stated contract.
`Proofs.lean` supplies the field, scalar, and adapter proofs.

The integer operations and their laws are fields of `AnodizedIntModel`.

Operators and in-place methods delegate to the specified field and scalar operations.
The constant accessors carry their contracts next to the constants in `field` and `scalar`.
The constructors and indexing traits have adjacent value-returning adapters. The blanket-trait
adapter is grouped with the conditional field operations implemented here.
-/

open Aeneas Std.Result
open e04

/-- The extracted precondition implies the postcondition for `e04.field.FieldElement51.reduce`. -/
recall fn_pre_implies_post_field_FieldElement51_reduce :
  ∀ (limbs : Aeneas.Std.Array Std.U64 5#usize),
    field.FieldElement51.__anodized_fn_requires_reduce limbs = ok true →
    field.FieldElement51.reduce limbs ⦃ result =>
      field.FieldElement51.__anodized_fn_ensures_reduce limbs result = ok true ⦄

/-- The extracted precondition implies the postcondition for `e04.field.ops.mul.m`. -/
recall fn_pre_implies_post_field_ops_mul_m :
  ∀ (x : Std.U64) (y : Std.U64),
    field.ops.mul.__anodized_fn_requires_m x y = ok true →
    field.ops.mul.m x y ⦃ result =>
      field.ops.mul.__anodized_fn_ensures_m x y result = ok true ⦄

-- This contract uses integer conversion, multiplication, and equality.
/-- info: 'fn_pre_implies_post_field_ops_mul_m' depends on axioms: [propext, Anodized.logic, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms fn_pre_implies_post_field_ops_mul_m

/-- The extracted precondition implies the postcondition for `e04.field.FieldElement51.to_bytes`. -/
recall fn_pre_implies_post_field_FieldElement51_to_bytes :
  ∀ (self : field.FieldElement51),
    field.FieldElement51.__anodized_fn_requires_to_bytes self = ok true →
    field.FieldElement51.to_bytes self ⦃ result =>
      field.FieldElement51.__anodized_fn_ensures_to_bytes self result = ok true ⦄

/-- The extracted precondition implies the postcondition for `e04.field.FieldElement51.pow2k`. -/
recall fn_pre_implies_post_field_FieldElement51_pow2k :
  ∀ (self : field.FieldElement51) (k : Std.U32),
    field.FieldElement51.__anodized_fn_requires_pow2k self k = ok true →
    field.FieldElement51.pow2k self k ⦃ result =>
      field.FieldElement51.__anodized_fn_ensures_pow2k self k result = ok true ⦄

/-- The extracted precondition implies the postcondition for `e04.field.FieldElement51.square`. -/
recall fn_pre_implies_post_field_FieldElement51_square :
  ∀ (self : field.FieldElement51),
    field.FieldElement51.__anodized_fn_requires_square self = ok true →
    field.FieldElement51.square self ⦃ result =>
      field.FieldElement51.__anodized_fn_ensures_square self result = ok true ⦄

/-- The extracted precondition implies the postcondition for `e04.field.FieldElement51.square2`. -/
recall fn_pre_implies_post_field_FieldElement51_square2 :
  ∀ (self : field.FieldElement51),
    field.FieldElement51.__anodized_fn_requires_square2 self = ok true →
    field.FieldElement51.square2 self ⦃ result =>
      field.FieldElement51.__anodized_fn_ensures_square2 self result = ok true ⦄

/-- The extracted precondition implies the postcondition for `e04.field.square_limbs.m`. -/
recall fn_pre_implies_post_field_square_limbs_m :
  ∀ (x : Std.U64) (y : Std.U64),
    field.square_limbs.__anodized_fn_requires_m x y = ok true →
    field.square_limbs.m x y ⦃ result =>
      field.square_limbs.__anodized_fn_ensures_m x y result = ok true ⦄

/-- The extracted precondition implies the postcondition for `e04.field.square_limbs`. -/
recall fn_pre_implies_post_field_square_limbs :
  ∀ (a : Aeneas.Std.Array Std.U64 5#usize),
    field.__anodized_fn_requires_square_limbs a = ok true →
    field.square_limbs a ⦃ result =>
      field.__anodized_fn_ensures_square_limbs a result = ok true ⦄

/-- The extracted precondition implies the postcondition for `e04.scalar.m`. -/
recall fn_pre_implies_post_scalar_m :
  ∀ (x : Std.U64) (y : Std.U64),
    scalar.__anodized_fn_requires_m x y = ok true →
    scalar.m x y ⦃ result =>
      scalar.__anodized_fn_ensures_m x y result = ok true ⦄

/-- The extracted precondition implies the postcondition for `e04.scalar.Scalar52.from_bytes`. -/
recall fn_pre_implies_post_scalar_Scalar52_from_bytes :
  ∀ (bytes : Aeneas.Std.Array Std.U8 32#usize),
    scalar.Scalar52.__anodized_fn_requires_from_bytes bytes = ok true →
    scalar.Scalar52.from_bytes bytes ⦃ result =>
      scalar.Scalar52.__anodized_fn_ensures_from_bytes bytes result = ok true ⦄

/-- The extracted precondition implies the postcondition for `e04.scalar.Scalar52.from_bytes_wide`. -/
recall fn_pre_implies_post_scalar_Scalar52_from_bytes_wide :
  ∀ (bytes : Aeneas.Std.Array Std.U8 64#usize),
    scalar.Scalar52.__anodized_fn_requires_from_bytes_wide bytes = ok true →
    scalar.Scalar52.from_bytes_wide bytes ⦃ result =>
      scalar.Scalar52.__anodized_fn_ensures_from_bytes_wide bytes result = ok true ⦄

/-- The extracted precondition implies the postcondition for `e04.scalar.Scalar52.to_bytes`. -/
recall fn_pre_implies_post_scalar_Scalar52_to_bytes :
  ∀ (self : scalar.Scalar52),
    scalar.Scalar52.__anodized_fn_requires_to_bytes self = ok true →
    scalar.Scalar52.to_bytes self ⦃ result =>
      scalar.Scalar52.__anodized_fn_ensures_to_bytes self result = ok true ⦄

/-- The extracted precondition implies the postcondition for `e04.scalar.Scalar52.add`. -/
recall fn_pre_implies_post_scalar_Scalar52_add :
  ∀ (a : scalar.Scalar52) (b : scalar.Scalar52),
    scalar.Scalar52.__anodized_fn_requires_add a b = ok true →
    scalar.Scalar52.add a b ⦃ result =>
      scalar.Scalar52.__anodized_fn_ensures_add a b result = ok true ⦄

/-- The extracted precondition implies the postcondition for `e04.scalar.Scalar52.sub`. -/
recall fn_pre_implies_post_scalar_Scalar52_sub :
  ∀ (a : scalar.Scalar52) (b : scalar.Scalar52),
    scalar.Scalar52.__anodized_fn_requires_sub a b = ok true →
    scalar.Scalar52.sub a b ⦃ result =>
      scalar.Scalar52.__anodized_fn_ensures_sub a b result = ok true ⦄

/-- The extracted precondition implies the postcondition for `e04.scalar.Scalar52.mul_internal`. -/
recall fn_pre_implies_post_scalar_Scalar52_mul_internal :
  ∀ (a : scalar.Scalar52) (b : scalar.Scalar52),
    scalar.Scalar52.__anodized_fn_requires_mul_internal a b = ok true →
    scalar.Scalar52.mul_internal a b ⦃ result =>
      scalar.Scalar52.__anodized_fn_ensures_mul_internal a b result = ok true ⦄

/-- The extracted precondition implies the postcondition for `e04.scalar.Scalar52.square_internal`. -/
recall fn_pre_implies_post_scalar_Scalar52_square_internal :
  ∀ (a : scalar.Scalar52),
    scalar.Scalar52.__anodized_fn_requires_square_internal a = ok true →
    scalar.Scalar52.square_internal a ⦃ result =>
      scalar.Scalar52.__anodized_fn_ensures_square_internal a result = ok true ⦄

/-- The extracted precondition implies the postcondition for `e04.scalar.Scalar52.montgomery_reduce`. -/
recall fn_pre_implies_post_scalar_Scalar52_montgomery_reduce :
  ∀ (limbs : Aeneas.Std.Array Std.U128 9#usize),
    scalar.Scalar52.__anodized_fn_requires_montgomery_reduce limbs = ok true →
    scalar.Scalar52.montgomery_reduce limbs ⦃ result =>
      scalar.Scalar52.__anodized_fn_ensures_montgomery_reduce limbs result = ok true ⦄

/-- The extracted precondition implies the postcondition for `e04.scalar.Scalar52.mul`. -/
recall fn_pre_implies_post_scalar_Scalar52_mul :
  ∀ (a : scalar.Scalar52) (b : scalar.Scalar52),
    scalar.Scalar52.__anodized_fn_requires_mul a b = ok true →
    scalar.Scalar52.mul a b ⦃ result =>
      scalar.Scalar52.__anodized_fn_ensures_mul a b result = ok true ⦄

/-- The extracted precondition implies the postcondition for `e04.scalar.Scalar52.square`. -/
recall fn_pre_implies_post_scalar_Scalar52_square :
  ∀ (self : scalar.Scalar52),
    scalar.Scalar52.__anodized_fn_requires_square self = ok true →
    scalar.Scalar52.square self ⦃ result =>
      scalar.Scalar52.__anodized_fn_ensures_square self result = ok true ⦄

/-- The extracted precondition implies the postcondition for `e04.scalar.Scalar52.montgomery_mul`. -/
recall fn_pre_implies_post_scalar_Scalar52_montgomery_mul :
  ∀ (a : scalar.Scalar52) (b : scalar.Scalar52),
    scalar.Scalar52.__anodized_fn_requires_montgomery_mul a b = ok true →
    scalar.Scalar52.montgomery_mul a b ⦃ result =>
      scalar.Scalar52.__anodized_fn_ensures_montgomery_mul a b result = ok true ⦄

/-- The extracted precondition implies the postcondition for `e04.scalar.Scalar52.montgomery_square`. -/
recall fn_pre_implies_post_scalar_Scalar52_montgomery_square :
  ∀ (self : scalar.Scalar52),
    scalar.Scalar52.__anodized_fn_requires_montgomery_square self = ok true →
    scalar.Scalar52.montgomery_square self ⦃ result =>
      scalar.Scalar52.__anodized_fn_ensures_montgomery_square self result = ok true ⦄

/-- The extracted precondition implies the postcondition for `e04.scalar.Scalar52.as_montgomery`. -/
recall fn_pre_implies_post_scalar_Scalar52_as_montgomery :
  ∀ (self : scalar.Scalar52),
    scalar.Scalar52.__anodized_fn_requires_as_montgomery self = ok true →
    scalar.Scalar52.as_montgomery self ⦃ result =>
      scalar.Scalar52.__anodized_fn_ensures_as_montgomery self result = ok true ⦄

/-- The extracted precondition implies the postcondition for `e04.scalar.Scalar52.from_montgomery`. -/
recall fn_pre_implies_post_scalar_Scalar52_from_montgomery :
  ∀ (self : scalar.Scalar52),
    scalar.Scalar52.__anodized_fn_requires_from_montgomery self = ok true →
    scalar.Scalar52.from_montgomery self ⦃ result =>
      scalar.Scalar52.__anodized_fn_ensures_from_montgomery self result = ok true ⦄

/-- The extracted precondition implies the postcondition for `e04.scalar.Scalar52.montgomery_reduce.part2`. -/
recall fn_pre_implies_post_scalar_Scalar52_montgomery_reduce_part2 :
  ∀ (sum : Std.U128),
    scalar.Scalar52.montgomery_reduce.__anodized_fn_requires_part2 sum = ok true →
    scalar.Scalar52.montgomery_reduce.part2 sum ⦃ result =>
      scalar.Scalar52.montgomery_reduce.__anodized_fn_ensures_part2 sum result = ok true ⦄

/-- The extracted precondition implies the postcondition for `e04.scalar.Scalar52.montgomery_reduce.part1`. -/
recall fn_pre_implies_post_scalar_Scalar52_montgomery_reduce_part1 :
  ∀ (sum : Std.U128),
    scalar.Scalar52.montgomery_reduce.__anodized_fn_requires_part1 sum = ok true →
    scalar.Scalar52.montgomery_reduce.part1 sum ⦃ result =>
      scalar.Scalar52.montgomery_reduce.__anodized_fn_ensures_part1 sum result = ok true ⦄

/-- The extracted precondition implies the postcondition for `e04.field.constructors.from_limbs`. -/
recall fn_pre_implies_post_field_constructors_from_limbs :
  ∀ (input : Aeneas.Std.Array Std.U64 5#usize),
    field.constructors.__anodized_fn_requires_from_limbs input = ok true →
    field.constructors.from_limbs input ⦃ result =>
      field.constructors.__anodized_fn_ensures_from_limbs input result = ok true ⦄

/-- The extracted precondition implies the postcondition for `e04.field.constructors.from_bytes`. -/
recall fn_pre_implies_post_field_constructors_from_bytes :
  ∀ (input : Aeneas.Std.Array Std.U8 32#usize),
    field.constructors.__anodized_fn_requires_from_bytes input = ok true →
    field.constructors.from_bytes input ⦃ result =>
      field.constructors.__anodized_fn_ensures_from_bytes input result = ok true ⦄

/-- The extracted precondition implies the postcondition for `e04.field.ops.add`. -/
recall fn_pre_implies_post_field_ops_add :
  ∀ (a : field.FieldElement51) (b : field.FieldElement51),
    field.ops.__anodized_fn_requires_add a b = ok true →
    field.ops.add a b ⦃ result =>
      field.ops.__anodized_fn_ensures_add a b result = ok true ⦄

/-- The extracted precondition implies the postcondition for `e04.field.ops.add_assign`. -/
recall fn_pre_implies_post_field_ops_add_assign :
  ∀ (a : field.FieldElement51) (b : field.FieldElement51),
    field.ops.__anodized_fn_requires_add_assign a b = ok true →
    field.ops.add_assign a b ⦃ result =>
      field.ops.__anodized_fn_ensures_add_assign a b result = ok true ⦄

/-- The extracted precondition implies the postcondition for `e04.field.ops.sub`. -/
recall fn_pre_implies_post_field_ops_sub :
  ∀ (a : field.FieldElement51) (b : field.FieldElement51),
    field.ops.__anodized_fn_requires_sub a b = ok true →
    field.ops.sub a b ⦃ result =>
      field.ops.__anodized_fn_ensures_sub a b result = ok true ⦄

/-- The extracted precondition implies the postcondition for `e04.field.ops.sub_assign`. -/
recall fn_pre_implies_post_field_ops_sub_assign :
  ∀ (a : field.FieldElement51) (b : field.FieldElement51),
    field.ops.__anodized_fn_requires_sub_assign a b = ok true →
    field.ops.sub_assign a b ⦃ result =>
      field.ops.__anodized_fn_ensures_sub_assign a b result = ok true ⦄

/-- The extracted precondition implies the postcondition for `e04.field.ops.mul`. -/
recall fn_pre_implies_post_field_ops_mul :
  ∀ (a : field.FieldElement51) (b : field.FieldElement51),
    field.ops.__anodized_fn_requires_mul a b = ok true →
    field.ops.mul a b ⦃ result =>
      field.ops.__anodized_fn_ensures_mul a b result = ok true ⦄

/-- The extracted precondition implies the postcondition for `e04.field.ops.mul_assign`. -/
recall fn_pre_implies_post_field_ops_mul_assign :
  ∀ (a : field.FieldElement51) (b : field.FieldElement51),
    field.ops.__anodized_fn_requires_mul_assign a b = ok true →
    field.ops.mul_assign a b ⦃ result =>
      field.ops.__anodized_fn_ensures_mul_assign a b result = ok true ⦄

/-- The extracted precondition implies the postcondition for `e04.field.ops.neg`. -/
recall fn_pre_implies_post_field_ops_neg :
  ∀ (a : field.FieldElement51),
    field.ops.__anodized_fn_requires_neg a = ok true →
    field.ops.neg a ⦃ result =>
      field.ops.__anodized_fn_ensures_neg a result = ok true ⦄

/-- The extracted precondition implies the postcondition for `e04.field.ops.negate`. -/
recall fn_pre_implies_post_field_ops_negate :
  ∀ (a : field.FieldElement51),
    field.ops.__anodized_fn_requires_negate a = ok true →
    field.ops.negate a ⦃ result =>
      field.ops.__anodized_fn_ensures_negate a result = ok true ⦄

/-- The extracted precondition implies the postcondition for `e04.field.ops.conditional_select`. -/
recall fn_pre_implies_post_field_ops_conditional_select :
  ∀ (a : field.FieldElement51) (b : field.FieldElement51) (choice : subtle.Choice),
    field.ops.__anodized_fn_requires_conditional_select a b choice = ok true →
    field.ops.conditional_select a b choice ⦃ result =>
      field.ops.__anodized_fn_ensures_conditional_select a b choice result = ok true ⦄

/-- The extracted precondition implies the postcondition for `e04.field.ops.conditional_assign`. -/
recall fn_pre_implies_post_field_ops_conditional_assign :
  ∀ (a : field.FieldElement51) (b : field.FieldElement51) (choice : subtle.Choice),
    field.ops.__anodized_fn_requires_conditional_assign a b choice = ok true →
    field.ops.conditional_assign a b choice ⦃ result =>
      field.ops.__anodized_fn_ensures_conditional_assign a b choice result = ok true ⦄

/-- The extracted precondition implies the postcondition for `e04.field.ops.conditional_swap`. -/
recall fn_pre_implies_post_field_ops_conditional_swap :
  ∀ (a : field.FieldElement51) (b : field.FieldElement51) (choice : subtle.Choice),
    field.ops.__anodized_fn_requires_conditional_swap a b choice = ok true →
    field.ops.conditional_swap a b choice ⦃ result =>
      field.ops.__anodized_fn_ensures_conditional_swap a b choice result = ok true ⦄

/-- The extracted precondition implies the postcondition for `e04.field.ops.conditional_negate`. -/
recall fn_pre_implies_post_field_ops_conditional_negate :
  ∀ (a : field.FieldElement51) (choice : subtle.Choice),
    field.ops.__anodized_fn_requires_conditional_negate a choice = ok true →
    field.ops.conditional_negate a choice ⦃ result =>
      field.ops.__anodized_fn_ensures_conditional_negate a choice result = ok true ⦄

/-- The extracted precondition implies the postcondition for `e04.field.constant_specs.zero`. -/
recall fn_pre_implies_post_field_constant_specs_zero :
  field.constant_specs.__anodized_fn_requires_zero = ok true →
    field.constant_specs.zero ⦃ result =>
      field.constant_specs.__anodized_fn_ensures_zero result = ok true ⦄

/-- The extracted precondition implies the postcondition for `e04.field.constant_specs.one`. -/
recall fn_pre_implies_post_field_constant_specs_one :
  field.constant_specs.__anodized_fn_requires_one = ok true →
    field.constant_specs.one ⦃ result =>
      field.constant_specs.__anodized_fn_ensures_one result = ok true ⦄

/-- The extracted precondition implies the postcondition for `e04.field.constant_specs.minus_one`. -/
recall fn_pre_implies_post_field_constant_specs_minus_one :
  field.constant_specs.__anodized_fn_requires_minus_one = ok true →
    field.constant_specs.minus_one ⦃ result =>
      field.constant_specs.__anodized_fn_ensures_minus_one result = ok true ⦄

/-- The extracted precondition implies the postcondition for `e04.scalar.ops.shr1_assign`. -/
recall fn_pre_implies_post_scalar_ops_shr1_assign :
  ∀ (a : scalar.Scalar52),
    scalar.ops.__anodized_fn_requires_shr1_assign a = ok true →
    scalar.ops.shr1_assign a ⦃ result =>
      scalar.ops.__anodized_fn_ensures_shr1_assign a result = ok true ⦄

/-- The extracted precondition implies the postcondition for `e04.scalar.ops.conditional_add_l`. -/
recall fn_pre_implies_post_scalar_ops_conditional_add_l :
  ∀ (a : scalar.Scalar52) (condition : subtle.Choice),
    scalar.ops.__anodized_fn_requires_conditional_add_l a condition = ok true →
    scalar.ops.conditional_add_l a condition ⦃ result =>
      scalar.ops.__anodized_fn_ensures_conditional_add_l a condition result = ok true ⦄

/-- The extracted precondition implies the postcondition for `e04.scalar.constant_specs.zero`. -/
recall fn_pre_implies_post_scalar_constant_specs_zero :
  scalar.constant_specs.__anodized_fn_requires_zero = ok true →
    scalar.constant_specs.zero ⦃ result =>
      scalar.constant_specs.__anodized_fn_ensures_zero result = ok true ⦄

/-- The extracted precondition implies the postcondition for `e04.scalar.indexing.index`. -/
recall fn_pre_implies_post_scalar_indexing_index :
  ∀ (a : scalar.Scalar52) (index : Std.Usize),
    scalar.indexing.__anodized_fn_requires_index a index = ok true →
    scalar.indexing.index a index ⦃ result =>
      scalar.indexing.__anodized_fn_ensures_index a index result = ok true ⦄

/-- The extracted precondition implies the postcondition for `e04.scalar.indexing.index_mut`. -/
recall fn_pre_implies_post_scalar_indexing_index_mut :
  ∀ (a : scalar.Scalar52) (index : Std.Usize) (new : Std.U64),
    scalar.indexing.__anodized_fn_requires_index_mut a index new = ok true →
    scalar.indexing.index_mut a index new ⦃ result =>
      scalar.indexing.__anodized_fn_ensures_index_mut a index new result = ok true ⦄
