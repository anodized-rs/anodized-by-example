module
public import AnodizedModel
public import translation.Types

/-! External functions used by the e04 translation. -/

@[expose] public section
open Aeneas Aeneas.Std e04
open anodized_logic.arithmetic (int)

/-- The optimizer barrier returns its input. -/
@[rust_fun "core::hint::black_box"]
def core.hint.black_box {T : Type _} (x : T) : Result T := Result.ok x

@[rust_fun
  "core::iter::range::{core::iter::traits::iterator::Iterator<core::ops::range::Range<@A>, @A>}::rev"]
axiom core.ops.range.Range.Insts.CoreIterTraitsIteratorIterator.rev
  {A : Type _} {Clause2_Clause0_Item : Type _} (StepInst : core.iter.range.Step
  A) (traitsdouble_endedDoubleEndedIteratorRangeClause2_Clause0_ItemInst :
  core.iter.traits.double_ended.DoubleEndedIterator (core.ops.range.Range A)
  Clause2_Clause0_Item) :
  core.ops.range.Range A → Result (core.iter.adapters.rev.Rev
    (core.ops.range.Range A))

@[rust_fun
  "anodized_logic::arithmetic::{core::clone::Clone<anodized_logic::arithmetic::int>}::clone"]
noncomputable def anodized_logic.arithmetic.int.Insts.CoreCloneClone.clone :
    int → Result int :=
  Anodized.logic.clone

@[rust_fun
  "anodized_logic::arithmetic::{core::cmp::PartialEq<anodized_logic::arithmetic::int, anodized_logic::arithmetic::int>}::eq"]
noncomputable def anodized_logic.arithmetic.int.Insts.CoreCmpPartialEqint.eq :
    int → int → Result Bool :=
  Anodized.logic.eq

@[rust_fun
  "anodized_logic::arithmetic::{core::cmp::PartialEq<anodized_logic::arithmetic::int, anodized_logic::arithmetic::int>}::ne"]
noncomputable def anodized_logic.arithmetic.int.Insts.CoreCmpPartialEqint.ne :
    int → int → Result Bool :=
  Anodized.logic.ne

@[rust_fun
  "anodized_logic::arithmetic::{core::cmp::PartialOrd<anodized_logic::arithmetic::int, anodized_logic::arithmetic::int>}::lt"]
noncomputable def anodized_logic.arithmetic.int.Insts.CoreCmpPartialOrdint.lt :
    int → int → Result Bool :=
  Anodized.logic.lt

@[rust_fun
  "anodized_logic::arithmetic::{core::cmp::PartialOrd<anodized_logic::arithmetic::int, anodized_logic::arithmetic::int>}::le"]
noncomputable def anodized_logic.arithmetic.int.Insts.CoreCmpPartialOrdint.le :
    int → int → Result Bool :=
  Anodized.logic.le

@[rust_fun
  "anodized_logic::arithmetic::{core::cmp::PartialOrd<anodized_logic::arithmetic::int, anodized_logic::arithmetic::int>}::ge"]
noncomputable def anodized_logic.arithmetic.int.Insts.CoreCmpPartialOrdint.ge :
    int → int → Result Bool :=
  Anodized.logic.ge

@[rust_fun
  "anodized_logic::arithmetic::{core::convert::From<anodized_logic::arithmetic::int, i32>}::from"]
noncomputable def anodized_logic.arithmetic.int.Insts.CoreConvertFromI32.from :
    Std.I32 → Result int :=
  Anodized.logic.fromI32

@[rust_fun
  "anodized_logic::arithmetic::{core::ops::arith::MulAssign<anodized_logic::arithmetic::int, i32>}::mul_assign"]
noncomputable def anodized_logic.arithmetic.int.Insts.CoreOpsArithMulAssignI32.mul_assign :
    int → Std.I32 → Result int :=
  Anodized.logic.mulAssignI32

@[rust_fun
  "anodized_logic::arithmetic::{core::ops::arith::Sub<anodized_logic::arithmetic::int, i32, anodized_logic::arithmetic::int>}::sub"]
noncomputable def anodized_logic.arithmetic.int.Insts.CoreOpsArithSubI32int.sub :
    int → Std.I32 → Result int :=
  Anodized.logic.subI32

@[rust_fun
  "anodized_logic::arithmetic::{core::ops::arith::Mul<i32, anodized_logic::arithmetic::int, anodized_logic::arithmetic::int>}::mul"]
noncomputable def I32.Insts.CoreOpsArithMulintint.mul :
    Std.I32 → int → Result int :=
  Anodized.logic.i32Mul

@[rust_fun
  "anodized_logic::arithmetic::{core::ops::arith::Add<anodized_logic::arithmetic::int, i32, anodized_logic::arithmetic::int>}::add"]
noncomputable def anodized_logic.arithmetic.int.Insts.CoreOpsArithAddI32int.add :
    int → Std.I32 → Result int :=
  Anodized.logic.addI32

@[rust_fun
  "anodized_logic::arithmetic::{core::convert::From<anodized_logic::arithmetic::int, u8>}::from"]
noncomputable def anodized_logic.arithmetic.int.Insts.CoreConvertFromU8.from :
    Std.U8 → Result int :=
  Anodized.logic.fromU8

@[rust_fun
  "anodized_logic::arithmetic::{core::convert::From<anodized_logic::arithmetic::int, u64>}::from"]
noncomputable def anodized_logic.arithmetic.int.Insts.CoreConvertFromU64.from :
    Std.U64 → Result int :=
  Anodized.logic.fromU64

@[rust_fun
  "anodized_logic::arithmetic::{core::convert::From<anodized_logic::arithmetic::int, u128>}::from"]
noncomputable def anodized_logic.arithmetic.int.Insts.CoreConvertFromU128.from :
    Std.U128 → Result int :=
  Anodized.logic.fromU128

@[rust_fun
  "anodized_logic::arithmetic::{core::ops::arith::Add<anodized_logic::arithmetic::int, anodized_logic::arithmetic::int, anodized_logic::arithmetic::int>}::add"]
noncomputable def anodized_logic.arithmetic.int.Insts.CoreOpsArithAddintint.add :
    int → int → Result int :=
  Anodized.logic.add

@[rust_fun
  "anodized_logic::arithmetic::{core::ops::arith::Mul<anodized_logic::arithmetic::int, anodized_logic::arithmetic::int, anodized_logic::arithmetic::int>}::mul"]
noncomputable def anodized_logic.arithmetic.int.Insts.CoreOpsArithMulintint.mul :
    int → int → Result int :=
  Anodized.logic.mul

@[rust_fun
  "anodized_logic::arithmetic::{core::ops::arith::Rem<anodized_logic::arithmetic::int, anodized_logic::arithmetic::int, anodized_logic::arithmetic::int>}::rem"]
noncomputable def anodized_logic.arithmetic.int.Insts.CoreOpsArithRemintint.rem :
    int → int → Result int :=
  Anodized.logic.rem
