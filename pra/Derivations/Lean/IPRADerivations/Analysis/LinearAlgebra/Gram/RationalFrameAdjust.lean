import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameColumns
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCongruenceRows

/-! # Removing the signed scale from a nonsingular frame

Factoring the signed scale on the left suffices to recover
nonsingularity of the raw coordinate matrix. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph.Coordinates

open_ipra
open RationalBlockMatrices (vcatMat blockDiagMat)
open RationalBlockTriangular (matNeg matNeg_congr_matEq matEq_vcatMat matMul_blockDiag_vcat
  matMul_vcat_left)
open RationalBorderScale (border)
open RationalDivision (rationalEq_trans rationalEq_symm)
open RationalKernelProduct (scalar_rows)
open RationalLocalExceptional (matMul_neg_left)
open RationalLocalSmith (nonzero_multiply_iff)
open RationalMatrixAlgebra
open RationalPrimeValuation (nonzero)
open RationalPrimeValuationOrder (nonzero_of_rationalEq)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)} {Y N h r d : PTm n}

theorem signed_adjustment (x : Coordinates n) (Y N h r d : PTm n) :
    let A := blockDiagMat (identityMat r) (matNeg (border N h) h h) r h
    let B := matMul (vcatMat x.constraint x.negPart r h d) Y (r+h) d (r+h)
    Γ ⊢[PRAAx] matEq (matMul A B (r+h) (r+h) (r+h)) (x.products Y N h r d) (r+h) (r+h) := by
  intro A B
  refine matEq_trans (matMul_congr_right A (r+h) (r+h) (r+h)
    (matMul_vcat_left _ _ Y r h d (r+h))) ?_
  refine matEq_trans (matMul_blockDiag_vcat _ _ _ _ r h (r+h))
    (matEq_vcatMat (matMul_id_left _ r (r+h)) ?_)
  exact matEq_trans (matMul_neg_left _ _ h h (r+h))
    (matNeg_congr_matEq (scalar_rows N _ (r+h) h))

theorem adjust_nonzero (x : Coordinates n)
    (nz : Γ ⊢[PRAAx] nonzero (determinant (x.products Y N h r d) (r+h))) :
    Γ ⊢[PRAAx] nonzero (determinant
      (matMul (vcatMat x.constraint x.negPart r h d) Y (r+h) d (r+h)) (r+h)) := by
  have eq := determinant_congr_matEq _ _ _ (x.signed_adjustment (Γ := Γ) Y N h r d)
  have prod := nonzero_of_rationalEq nz (rationalEq_trans (rationalEq_symm (determinant_matMul _ _ _)) eq)
  exact ((nonzero_multiply_iff _ _).iffMp prod).andE₂

#print axioms signed_adjustment
#print axioms adjust_nonzero

end LeanProofs.IPRA.Analysis.RationalMetricGraph.Coordinates
