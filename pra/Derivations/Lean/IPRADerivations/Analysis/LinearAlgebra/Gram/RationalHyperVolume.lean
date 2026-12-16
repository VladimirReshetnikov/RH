import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalGraphBasis
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalOrthogonalDeterminant
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalColumnShear
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalBorderPairing
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockPartitions

/-! # The negative hyperbolic form is an involution of absolute determinant one -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph

open_ipra
open Coordinates (hyper hyper_mul)
open GaussianRationalL1 (scalarAbs)
open GaussianRationalSyntheticBounds (natCode)
open RationalArgmin (rationalEq)
open RationalBlockPartitions (block_rows)
open RationalBlockTriangular (zeroMat matEq_vcatMat matEq_hcatMat matAdd_neg_cancel matAdd_zero_right)
open RationalBorderPairing (hcat_zero)
open RationalColumnShear (add_hcat)
open RationalDivision (rationalEq_trans rationalEq_symm)
open RationalLocalDefect (matEq_identityMat_blockDiag matEq_eq_matNeg_of_matAdd_zero)
open RationalMatrixAlgebra
open RationalOrthogonalDeterminant (abs_of_square_one)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem hyper_square (r : PTm n) :
    Γ ⊢[PRAAx] matEq (matMul (hyper r) (hyper r) (r+r) (r+r) (r+r)) (identityMat (r+r)) (r+r) (r+r) := by
  have rows := matEq_trans (matEq_identityMat_blockDiag (Γ := Γ) r r) (block_rows _ _ r r)
  have neg := matAdd_neg_cancel (Γ := Γ) (identityMat r) r r
  have z := matAdd_zero_right (Γ := Γ) (zeroMat r r) r r
  refine matEq_trans (hyper_mul _ _ r (r+r)) (matEq_symm (matEq_trans rows (matEq_vcatMat ?_ ?_)))
  · exact matEq_eq_matNeg_of_matAdd_zero (matEq_trans (add_hcat _ _ _ _ r r r)
      (matEq_trans (matEq_hcatMat neg z) (hcat_zero r r r)))
  exact matEq_eq_matNeg_of_matAdd_zero (matEq_trans (add_hcat _ _ _ _ r r r)
    (matEq_trans (matEq_hcatMat z neg) (hcat_zero r r r)))

theorem hyper_volume (r : PTm n) :
    Γ ⊢[PRAAx] rationalEq (scalarAbs (determinant (hyper r) (r+r))) (natCode one) :=
  abs_of_square_one (rationalEq_trans (rationalEq_symm (determinant_matMul _ _ (r+r)))
    (rationalEq_trans (determinant_congr_matEq _ _ _ (hyper_square r)) (determinant_identityMat _)))

#print axioms hyper_square
#print axioms hyper_volume

end LeanProofs.IPRA.Analysis.RationalMetricGraph
