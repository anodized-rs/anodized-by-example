module
public import Arithmetic.Model
public import Arithmetic.Scalar.Model
public import Arithmetic.External
public section

open Aeneas Aeneas.Std Result Aeneas.Std.WP curve25519
open e04.scalar (Scalar52)

namespace e04.scalar.Scalar52.Insts.CoreOpsIndexIndexMutUsizeU64

@[step]
theorem index_mut_spec (self : Scalar52) (index : Usize) (hindex : index.val < 5) :
    index_mut self index ⦃ (r : U64) (back : U64 → Scalar52) =>
      r = self[index.val]! ∧ ∀ x, back x = self.set index x ⦄ := by
  unfold index_mut
  step*
  subst_vars
  exact ⟨by simp_lists, fun _ => rfl⟩

end e04.scalar.Scalar52.Insts.CoreOpsIndexIndexMutUsizeU64
