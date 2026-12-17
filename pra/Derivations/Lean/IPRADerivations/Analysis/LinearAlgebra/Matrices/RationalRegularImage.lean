import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalImageCommutation
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCommutingBasis

/-! # Projectors onto principal ideals belong to the regular algebra -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.RationalImageProjector

open_ipra

open RationalCyclicAction (commutes)
open RationalCommutingBasis (regular_action)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricAdjoint)
open RationalPositiveDefiniteInverse (ratInv_mul_left)
open RationalPrimeValuation (nonzero subst_nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant subst_determinant)
open RationalStarAlgebraTraceForm (isStarAlg subst_isStarAlg basisTraceGram subst_basisTraceGram
  basisTraceGram_symmetric basisTraceGram_adjoint_regRep algStar regRep regRep_comm regRep_stdCol
  inRegAlg subst_regRep subst_algCoords stdCol subst_stdCol)
open RationalSymmetricFactorization (positivePivots symmetric_positive_nonzero)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E u C h x B P : PTm n}

theorem adjoint_regular (y : PTm n) (star : Γ ⊢[PRAAx] isStarAlg E u C h)
    (nz : Γ ⊢[PRAAx] nonzero (determinant (basisTraceGram E C h) h)) :
    Γ ⊢[PRAAx] matEq (metricAdjoint (basisTraceGram E C h) (regRep E h y) h)
      (regRep E h (algStar C h y)) h h := by
  have adj := basisTraceGram_adjoint_regRep E u C h y star
  refine matEq_trans (matMul_assoc _ _ _ _ _ _ _) (matEq_trans (matMul_congr_right _ _ _ _ adj) ?_)
  exact matEq_trans (matEq_symm (matMul_assoc _ _ _ _ _ _ _))
    (matEq_trans (matMul_congr_left _ _ _ _ (ratInv_mul_left _ _ nz)) (matMul_id_left _ _ _))

theorem commutes_regular (y : PTm n) (star : Γ ⊢[PRAAx] isStarAlg E u C h)
    (nz : Γ ⊢[PRAAx] nonzero (determinant (basisTraceGram E C h) h))
    (pr : Γ ⊢[PRAAx] projects (basisTraceGram E C h) (regRep E h x) B P h h) :
    Γ ⊢[PRAAx] commutes (regRep E h y) P h :=
  commutation (basisTraceGram_symmetric _ _ _ _ star) nz pr (adjoint_regular y star nz)
    (regRep_comm _ _ _ _ _ star.andE₁) (regRep_comm _ _ _ _ _ star.andE₁)

theorem regular_image (star : Γ ⊢[PRAAx] isStarAlg E u C h)
    (nz : Γ ⊢[PRAAx] nonzero (determinant (basisTraceGram E C h) h))
    (pr : Γ ⊢[PRAAx] projects (basisTraceGram E C h) (regRep E h x) B P h h) :
    Γ ⊢[PRAAx] inRegAlg E u h P := by
  unfold inRegAlg
  apply matEq_symm
  apply matEq_of_action
  unfold sameAction
  ipra_enter [hi] with [star,nz,pr] using [subst_matEq,subst_matMul,subst_stdCol,subst_regRep,
    subst_algCoords,subst_isStarAlg,subst_nonzero,subst_determinant,subst_basisTraceGram,subst_projects]
  ipra_scope i sh _
  have hcol := regRep_stdCol (sh E) (sh h) i hi
  have comm := commutes_regular (stdCol (sh h) i) star nz pr
  refine regular_action star.andE₁.andE₁.andE₁ star.andE₁.andE₂ hi ?_ (matEq_refl _ _ _)
  exact matEq_trans (matMul_congr_left _ _ _ _ (matEq_symm hcol))
    (matEq_trans comm (matMul_congr_right _ _ _ _ hcol))

#print axioms adjoint_regular
#print axioms regular_image

end LeanProofs.IPRA.Analysis.RationalImageProjector
