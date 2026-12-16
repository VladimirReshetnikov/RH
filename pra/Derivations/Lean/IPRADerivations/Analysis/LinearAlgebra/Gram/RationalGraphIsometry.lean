import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalSelectedPairing
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalKernelCoordinates

/-! # Isometries obtained from a section of a constrained graph

Evaluating the row identity on a section X eliminates the constraint
term. When H is nonsingular the remaining form is invertible, so the
discrepancy between B and the isometry composed with A factors through R. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph

open_ipra
open RationalBlockTriangular (zeroMat matAdd matAdd_zero_right matAdd_congr_matEq matMul_zero_right)
open RationalDivision (rationalEq_symm rationalEq_trans)
open RationalKernelProduct (cancel_left)
open RationalLocalExceptional (matMul_add_left matMul_add_right)
open RationalLocalSmith (nonzero_multiply_iff)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram)
open RationalPositiveDefiniteInverse (ratInv ratInv_mul_right)
open RationalPrimeValuation (nonzero)
open RationalPrimeValuationOrder (nonzero_of_rationalEq)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalSelectedTests (forms)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {G H A B X K R b d r : PTm n}

theorem isometry
    (row : Γ ⊢[PRAAx] matEq (matMul H A b b d)
      (matAdd (matMul (forms G (matMul B X b d b) b b) B b b d) (matMul K R b r d) b d) b d)
    (sec : Γ ⊢[PRAAx] matEq (matMul A X b d b) (identityMat b) b b)
    (ker : Γ ⊢[PRAAx] matEq (matMul R X r d b) (zeroMat r b) r b) :
    Γ ⊢[PRAAx] matEq (metricGram G (matMul B X b d b) b b) H b b := by
  let P := forms G (matMul B X b d b) b b
  have left := matEq_trans (matMul_assoc H A X b b d b)
    (matEq_trans (matMul_congr_right H b b b sec) (matMul_id_right H b b))
  have vanish := matEq_trans (matMul_assoc K R X b r d b)
    (matEq_trans (matMul_congr_right K b r b ker) (matMul_zero_right b r b K))
  have right := matEq_trans (matMul_congr_left X b d b row)
    (matEq_trans (matMul_add_left _ _ X b d b)
      (matEq_trans (matAdd_congr_matEq (matMul_assoc P B X b b d b) vanish) (matAdd_zero_right _ b b)))
  exact matEq_trans (matEq_symm right) left

theorem correction
    (row : Γ ⊢[PRAAx] matEq (matMul H A b b d)
      (matAdd (matMul (forms G (matMul B X b d b) b b) B b b d) (matMul K R b r d) b d) b d)
    (sec : Γ ⊢[PRAAx] matEq (matMul A X b d b) (identityMat b) b b)
    (ker : Γ ⊢[PRAAx] matEq (matMul R X r d b) (zeroMat r b) r b)
    (nz : Γ ⊢[PRAAx] nonzero (determinant H b)) :
    let F := matMul B X b d b
    let D := matMul (ratInv (forms G F b b) b) K b b r
    Γ ⊢[PRAAx] matEq (matMul F A b b d) (matAdd B (matMul D R b r d) b d) b d := by
  intro F D
  let P := forms G F b b
  have iso := isometry row sec ker
  have prod := rationalEq_trans (rationalEq_symm (determinant_matMul P F b))
    (determinant_congr_matEq _ _ b iso)
  have np := ((nonzero_multiply_iff _ _).iffMp (nonzero_of_rationalEq nz prod)).andE₁
  have solve := matEq_trans (matEq_symm (matMul_assoc P (ratInv P b) K b b b r))
    (matEq_trans (matMul_congr_left K b b r (ratInv_mul_right P b np)) (matMul_id_left K b r))
  have extra := matEq_trans (matEq_symm (matMul_assoc P D R b b r d)) (matMul_congr_left R b r d solve)
  refine cancel_left np (matEq_trans (matEq_symm (matMul_assoc P F A b b b d)) ?_)
  exact matEq_trans (matMul_congr_left A b b d iso) (matEq_trans row
    (matEq_symm (matEq_trans (matMul_add_right P B _ b b d) (matAdd_congr_matEq (matEq_refl _ b d) extra))))

#print axioms isometry
#print axioms correction

end LeanProofs.IPRA.Analysis.RationalMetricGraph
