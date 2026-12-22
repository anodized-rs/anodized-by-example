module
public import Proofs.Scalar.Add
public import Proofs.Scalar.AsMontgomery
public import Proofs.Scalar.ConditionalAddL
public import Proofs.Scalar.FromBytes
public import Proofs.Scalar.FromBytesWide
public import Proofs.Scalar.FromMontgomery
public import Proofs.Scalar.Index
public import Proofs.Scalar.MontgomeryMul
public import Proofs.Scalar.MontgomeryReduce
public import Proofs.Scalar.MontgomerySquare
public import Proofs.Scalar.Mul
public import Proofs.Scalar.MulInternal
public import Proofs.Scalar.Shr1Assign
public import Proofs.Scalar.Square
public import Proofs.Scalar.SquareInternal
public import Proofs.Scalar.Sub
public import Proofs.Scalar.ToBytes
public section

open Aeneas Std Result e04 Anodized

theorem fn_pre_implies_post_scalar_zero : contract scalar.zero := by
  simp_contract
  unfold scalar.Scalar52.ZERO
  simp only [scalar.Scalar52.asNat_def, Array.asNat_def]
  decide
