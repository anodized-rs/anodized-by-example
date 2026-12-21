module
public import Arithmetic.Model
public import Arithmetic.Helpers.Array
public import Arithmetic.Helpers.Bitwise
public section

/-! # Opt-in `step` specs

Alternative `step` specs for library functions, registered as scoped attributes so that a
proof activates them with `open scoped …`. They are registered once, here: re-registering a `step`
theorem in a file that imports another registration triggers a warning. -/

open Aeneas Aeneas.Std

/- Array and slice reads described with `getElem!`. -/
namespace Helpers.IndexStep
attribute [scoped step_simps] e04.scalar.Scalar52.Insts.CoreOpsIndexIndexUsizeU64.index
attribute [scoped step] Array.index_usize_getElem!_spec Slice.index_usize_getElem!_spec
end Helpers.IndexStep

/- Array updates described with `getElem!`. -/
namespace Helpers.UpdateStep
attribute [scoped step] Array.update_getElem!_spec
end Helpers.UpdateStep

/- `index_usize` on array literals, with the result as a list element. -/
namespace Helpers.MakeStep
attribute [scoped step] Array.index_usize_make_spec
end Helpers.MakeStep

/- Masking with `2 ^ n - 1` as reduction modulo `2 ^ n` (`n` is inferred from a local
hypothesis `m.val = 2 ^ n - 1`). -/
namespace Helpers.MaskStep
attribute [scoped step] UScalar.and_two_pow_sub_one_spec
end Helpers.MaskStep
