import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalConnectedField

/-! # Every regular idempotent is fixed by the positive trace involution -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.RationalImageProjector

open_ipra

open RationalIndependentColumns (idempotent)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricAdjoint metricAdjoint_eq_of_self_adjoint)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalStarAlgebraTraceForm (isStarAlg basisTraceGram basisTraceGram_symmetric algStar
  regRep algCoords algCoords_regRep inRegAlg)
open RationalSymmetricFactorization (positivePivots symmetric_positive_nonzero)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E u C h x P B : PTm n}

theorem equals_projection (star : Γ ⊢[PRAAx] isStarAlg E u C h)
    (nz : Γ ⊢[PRAAx] nonzero (determinant (basisTraceGram E C h) h))
    (pr : Γ ⊢[PRAAx] projects (basisTraceGram E C h) (regRep E h x) B P h h)
    (idem : Γ ⊢[PRAAx] idempotent (regRep E h x) h) :
    Γ ⊢[PRAAx] matEq (regRep E h x) P h h := by
  have comm := commutes_regular x star nz pr
  have fac := pr.andE₂.andE₁
  refine matEq_trans (matEq_symm pr.andE₂.andE₂) (matEq_trans (matEq_symm comm) ?_)
  refine matEq_trans (matMul_congr_right _ _ _ _ (matEq_symm fac)) ?_
  exact matEq_trans (matEq_symm (matMul_assoc _ _ _ _ _ _ _))
    (matEq_trans (matMul_congr_left _ _ _ _ idem) fac)

theorem fixed_regular (star : Γ ⊢[PRAAx] isStarAlg E u C h)
    (piv : Γ ⊢[PRAAx] positivePivots (basisTraceGram E C h) h)
    (idem : Γ ⊢[PRAAx] idempotent (regRep E h x) h) :
    Γ ⊢[PRAAx] matEq (algStar C h x) x h one := by
  have sym := basisTraceGram_symmetric _ _ _ _ star
  have nz := symmetric_positive_nonzero _ _ sym piv
  have pr := image (regRep E h x) h sym piv
  have eq := equals_projection star nz pr idem
  have adj := metricAdjoint_eq_of_self_adjoint _ _ _ nz pr.andE₁.andE₂
  have same := matEq_trans (matEq_symm (adjoint_regular x star nz))
    (matEq_trans (adjoint_congr _ eq) (matEq_trans adj (matEq_symm eq)))
  exact matEq_trans (matEq_symm (algCoords_regRep _ _ _ _ star.andE₁.andE₁))
    (matEq_trans (matMul_congr_left u h h one same) (algCoords_regRep _ _ _ _ star.andE₁.andE₁))

theorem fixed_coordinates (star : Γ ⊢[PRAAx] isStarAlg E u C h)
    (piv : Γ ⊢[PRAAx] positivePivots (basisTraceGram E C h) h)
    (reg : Γ ⊢[PRAAx] inRegAlg E u h P) (idem : Γ ⊢[PRAAx] idempotent P h) :
    let v := algCoords P u h
    Γ ⊢[PRAAx] matEq (algStar C h v) v h one := by
  apply fixed_regular star piv
  have eq := matEq_symm reg
  exact matEq_trans (matMul_congr_left _ _ _ _ eq) (matEq_trans (matMul_congr_right _ _ _ _ eq)
    (matEq_trans idem reg))

#print axioms fixed_regular
#print axioms fixed_coordinates

end LeanProofs.IPRA.Analysis.RationalImageProjector
