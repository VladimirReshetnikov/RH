import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalStarAlgebraTraceForm

/-! # Nonsingularity of repeated blocks from a nonsingular scalar multiple -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalSplitColumn

open_ipra
open GaussianRationalSyntheticBounds (natCode)
open RationalLocalInversion (scaleMat determinant_scaleMat)
open RationalMatrixAlgebra (matEq determinant_congr_matEq)
open RationalPrimeValuation (nonzero nonzero_mul_iff nonzero_iff_of_rationalEq)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalStarAlgebraTraceForm (blockMetric determinant_blockMetric_nonzero)

variable {n : ℕ} {Γ : List (Fm PTm n)} {W h M δ : PTm n}

theorem block_nonsingular (N : PTm n) (nz : Γ ⊢[PRAAx] nonzero (determinant W h))
    (eq : Γ ⊢[PRAAx] matEq W (scaleMat (natCode M) δ h h) h h) :
    Γ ⊢[PRAAx] nonzero (determinant (blockMetric δ N h) (N*h)) := by
  have scaled := (nonzero_iff_of_rationalEq (determinant_congr_matEq _ _ _ eq)).iffMp nz
  have prod := (nonzero_iff_of_rationalEq (determinant_scaleMat _ _ _)).iffMp scaled
  have block := ((nonzero_mul_iff _ _).iffMp prod).andE₂
  exact determinant_blockMetric_nonzero N block

#print axioms block_nonsingular

end LeanProofs.IPRA.Analysis.RationalSplitColumn
