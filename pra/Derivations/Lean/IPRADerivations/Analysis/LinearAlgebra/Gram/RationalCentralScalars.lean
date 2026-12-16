import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalStarAlgebraTraceForm

/-! # Nonsingularity of repeated blocks from a nonsingular scalar multiple -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalSplitColumn

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.PhiLower (prime_two)
open GaussianRationalSyntheticBounds (natCode)
open RationalDivision (rationalEq_symm)
open RationalLocalInversion (scaleMat determinant_scaleMat)
open RationalLocalSmith (nonzero_multiply_iff)
open RationalMatrixAlgebra (matEq determinant_congr_matEq)
open RationalPrimeValuation (nonzero value_power)
open RationalPrimeValuationOrder (nonzero_of_rationalEq)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalStarAlgebraTraceForm (blockMetric determinant_blockMetric)

variable {n : ℕ} {Γ : List (Fm PTm n)} {W h M δ : PTm n}

theorem block_nonsingular (N : PTm n) (nz : Γ ⊢[PRAAx] nonzero (determinant W h))
    (eq : Γ ⊢[PRAAx] matEq W (scaleMat (natCode M) δ h h) h h) :
    Γ ⊢[PRAAx] nonzero (determinant (blockMetric δ N h) (N*h)) := by
  have scaled := nonzero_of_rationalEq nz (rationalEq_symm (determinant_congr_matEq _ _ _ eq))
  have prod := nonzero_of_rationalEq scaled (rationalEq_symm (determinant_scaleMat _ _ _))
  have block := ((nonzero_multiply_iff _ _).iffMp prod).andE₂
  exact nonzero_of_rationalEq (value_power two _ N prime_two block).andE₁ (determinant_blockMetric δ N h)

#print axioms block_nonsingular

end LeanProofs.IPRA.Analysis.RationalSplitColumn
