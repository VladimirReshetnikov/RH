import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalConnectedField
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalNaturalScaling

/-! # An idempotent in the scalar line is zero or one -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.RationalImageProjector

open_ipra

open RationalDivision (reciprocal rationalEq_of_eq rationalEq_refl multiply_reciprocal_left)
open RationalIndependentColumns (idempotent)
open RationalLocalInversion (scaleMat scaleMat_mul_right scaleMat_scaleMat scaleMat_congr_matEq scaleMat_one)
open RationalLocalSmith (nonzero_or_rationalEq_zero)
open RationalMatrixAlgebra
open RationalNaturalScaling (scale_zero)
open RationalPrimeValuation (nonzero)
open RationalStarAlgebraTraceForm (inRegAlg algCoords regRep_congr_matEq regRep_scale isRatAlg)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E u h P s : PTm n}

theorem unscale (A m k : PTm n) (nz : Γ ⊢[PRAAx] nonzero s) :
    Γ ⊢[PRAAx] matEq (scaleMat (reciprocal s) (scaleMat s A m k) m k) A m k :=
  matEq_trans (scaleMat_scaleMat _ _ _ _ _) (matEq_trans
    (scaleMat_congr_matEq (rationalEq_of_eq (multiply_reciprocal_left s nz)) (matEq_refl _ _ _))
    (scaleMat_one _ _ _))

theorem scalar_idempotent (e : Γ ⊢[PRAAx] matEq P (scaleMat s (identityMat h) h h) h h)
    (idem : Γ ⊢[PRAAx] idempotent P h) : Γ ⊢[PRAAx] trivialIdempotent P h := by
  ipra_rcases nonzero_or_rationalEq_zero s as nz | z with [e,idem]
  · have eq := matEq_trans (matMul_congr_left P h h h (matEq_symm e)) (matEq_trans idem e)
    have scale := matEq_trans (matEq_symm (scaleMat_congr_matEq (rationalEq_refl s)
      (matMul_id_left P h h))) (matEq_trans (matEq_symm (scaleMat_mul_right _ _ _ _ _ _)) eq)
    exact .orI₂ (matEq_trans (matEq_symm (unscale P h h nz))
      (matEq_trans (scaleMat_congr_matEq (rationalEq_refl _) scale) (unscale _ _ _ nz)))
  · exact .orI₁ (matEq_trans e (matEq_trans (scaleMat_congr_matEq z (matEq_refl _ _ _))
      (scale_zero _ _ _)))

theorem scalar_coordinates (alg : Γ ⊢[PRAAx] isRatAlg E u h)
    (reg : Γ ⊢[PRAAx] inRegAlg E u h P) (idem : Γ ⊢[PRAAx] idempotent P h)
    (line : Γ ⊢[PRAAx] matEq (algCoords P u h) (scaleMat s u h one) h one) :
    Γ ⊢[PRAAx] trivialIdempotent P h :=
  scalar_idempotent (matEq_trans reg (matEq_trans (regRep_congr_matEq line)
    (matEq_trans (regRep_scale _ _ _ _) (scaleMat_congr_matEq (rationalEq_refl _) alg.andE₂.andE₁)))) idem

#print axioms scalar_coordinates

end LeanProofs.IPRA.Analysis.RationalImageProjector
