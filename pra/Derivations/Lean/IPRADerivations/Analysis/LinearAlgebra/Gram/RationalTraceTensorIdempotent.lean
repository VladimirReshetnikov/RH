import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalConnectedField
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalKroneckerProduct

/-! # An idempotent repeated from a field is trivial -/

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph

open_ipra

open GaussianPolynomialDeterminantTerms (cell subst_cell)
open RationalAlgebra (multiply_congr)
open RationalArgmin (subst_rationalEq)
open RationalBlockTriangular (zeroMat subst_zeroMat zeroMat_at)
open RationalDivision (rationalEq_of_eq multiply_zero_right)
open RationalKroneckerProduct (matKron_congr_matEq matKron_at lt_factor_right
  nonzero_determinant_matKron)
open RationalMetricPairing (nonzero_det_of_left_inverse)
open RationalPrimeValuationOrder (nonzero_of_rationalEq)
open RationalBlockAlgebraDeterminant (isRatField isRatField_zero_or_nonzero_regRep)
open RationalImageProjector (trivialIdempotent invertible_idempotent)
open RationalIndependentColumns (idempotent)
open RationalStarAlgebraTraceForm (blockMetric subst_blockMetric regRep)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {P F b h k y : PTm n}

theorem block_zero (h k : PTm n) :
    Γ ⊢[PRAAx] matEq (blockMetric (zeroMat k k) h k) (zeroMat (h*k) (h*k)) (h*k) (h*k) := by
  unfold matEq matEqRow
  ipra_enter [hi,hj] using [subst_rationalEq,subst_cell,subst_blockMetric,subst_zeroMat]
  ipra_scope [i,j] _ _
  have row := (div_mod_at (x := i) (lt_factor_right hi)).andE₂
  have col := (div_mod_at (x := j) (lt_factor_right hj)).andE₂
  exact rationalEq_of_eq ((matKron_at _ _ _ _ _ _ _ _ hi hj).eqTrans
    ((multiply_congr (.eqRefl _) (zeroMat_at _ _ _ _ row col)).eqTrans
      ((multiply_zero_right _).eqTrans (zeroMat_at _ _ _ _ hi hj).eqSymm)))

theorem trivial_block (f : Γ ⊢[PRAAx] isRatField F b k)
    (e : Γ ⊢[PRAAx] idempotent P (h*k))
    (eq : Γ ⊢[PRAAx] matEq P (blockMetric (regRep F k y) h k) (h*k) (h*k)) :
    Γ ⊢[PRAAx] trivialIdempotent P (h*k) := by
  ipra_rcases isRatField_zero_or_nonzero_regRep f y as z | nz with [e,eq]
  · exact .orI₁ (matEq_trans eq (matEq_trans (matKron_congr_matEq (matEq_refl _ _ _) z)
      (block_zero h k)))
  · exact .orI₂ (invertible_idempotent e (nonzero_of_rationalEq
      (nonzero_determinant_matKron _ _ _ _ (nonzero_det_of_left_inverse _ _ _ (matMul_id_left _ _ _)) nz)
      (determinant_congr_matEq _ _ _ eq)))

#print axioms trivial_block

end LeanProofs.IPRA.Analysis.RationalMetricGraph
