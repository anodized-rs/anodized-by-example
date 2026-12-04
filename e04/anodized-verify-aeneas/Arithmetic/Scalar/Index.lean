module
public import Arithmetic.Model
public import Arithmetic.Scalar.Model
public import Arithmetic.External
public section

open Aeneas Aeneas.Std Result Aeneas.Std.WP curve25519
open e04.scalar (Scalar52)

namespace e04.scalar.Scalar52.Insts.CoreOpsIndexIndexUsizeU64

@[step]
theorem index_spec (self : Scalar52) (index : Usize) (hindex : index.val < 5) :
    CoreOpsIndexIndexUsizeU64.index self index ⦃ (r : U64) =>
      r = self[index.val]! ⦄ := by
  unfold CoreOpsIndexIndexUsizeU64.index
  step*
  simp_lists [*]

end e04.scalar.Scalar52.Insts.CoreOpsIndexIndexUsizeU64
