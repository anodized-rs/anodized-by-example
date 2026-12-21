module
public import Proofs.Contracts
public import Proofs.Shared.Array
public section

open Aeneas Std Result e04 Anodized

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
