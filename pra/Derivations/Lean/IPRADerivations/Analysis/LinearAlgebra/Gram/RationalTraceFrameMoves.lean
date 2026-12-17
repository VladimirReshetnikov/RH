import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameLiftLabel
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameTransition

/-! # Compute changes of frame from a common reduction -/

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants

open_ipra

open GaussianRationalSyntheticBounds (natCode)
open RationalBlockTriangular (matAdd matAdd_comm matAdd_congr_matEq)
open RationalDeterminantPrimeIntegral (integerMatrix)
open RationalIntegralBlocks (integer_add integer_neg integer_mul)
open RationalLocalExceptional (matMul_add_right)
open RationalLocalInversion (scaleMat scaleMat_mul_left)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub matAdd_sub_cancel)
open RationalMetricPairing (difference_of_common_reduction)
open RationalPositiveDefiniteInverse (ratInv ratInv_mul_left)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalSplitColumn (matrixLift transition transition_right)

structure FrameLift (n : ℕ) where
  matrix : PTm n
  step : PTm n

namespace FrameLift

variable {n : ℕ} {Γ : List (Fm PTm n)} {x y : FrameLift n} {R M d W G : PTm n}

def reduced (x : FrameLift n) (R M d : PTm n) :=
  nonzero (determinant x.matrix d) ⋏ integerMatrix (ratInv x.matrix d) d ⋏
    integerMatrix x.step d ⋏
    matEq x.matrix (matAdd R (scaleMat (natCode M) x.step d d) d d) d d

theorem of_matrixLift (h : Γ ⊢[PRAAx] matrixLift W G R x.matrix x.step M d) :
    Γ ⊢[PRAAx] x.reduced R M d := by
  unfold matrixLift at h
  ipra_rcases h as ⟨nz,_,inv,step,eq,_⟩
  exact .andI nz (.andI inv (.andI step eq))

def project (x : FrameLift n) (P t d : PTm n) := matMul P x.matrix t d d

/-- The quotient has the sign of I − X⁻¹Y. -/
def quotient (x y : FrameLift n) (d : PTm n) :=
  matMul (ratInv x.matrix d) (matSub x.step y.step d d) d d d

theorem change (P t : PTm n) (hx : Γ ⊢[PRAAx] x.reduced R M d)
    (hy : Γ ⊢[PRAAx] y.reduced R M d) :
    let T := transition x.matrix y.matrix d
    Γ ⊢[PRAAx] integerMatrix (x.quotient y d) d ⋏
      matEq (matMul (x.project P t d) T t d d) (y.project P t d) t d ⋏
      matEq (identityMat d) (matAdd T (scaleMat (natCode M) (x.quotient y d) d d) d d) d d := by
  unfold reduced at hx hy
  ipra_rcases hx as ⟨nz,inv,ix,ex⟩
  ipra_rcases hy as ⟨_,_,iy,ey⟩
  refine .andI (integer_mul inv (integer_add ix (integer_neg iy))) (.andI ?_ ?_)
  · exact matEq_trans (matMul_assoc P x.matrix _ t d d d)
      (matMul_congr_right P t d d (transition_right y.matrix nz))
  have diff := difference_of_common_reduction y.matrix x.matrix R y.step x.step d M ey ex
  have sum := matEq_trans (matEq_symm (matAdd_sub_cancel x.matrix y.matrix d d))
    (matEq_trans (matAdd_comm _ y.matrix d d)
      (matAdd_congr_matEq (matEq_refl y.matrix d d) (matEq_symm diff)))
  let L := ratInv x.matrix d
  exact matEq_trans (matEq_symm (ratInv_mul_left x.matrix d nz))
    (matEq_trans (matMul_congr_right L d d d sum)
      (matEq_trans (matMul_add_right L y.matrix _ d d d)
        (matAdd_congr_matEq (matEq_refl _ d d) (scaleMat_mul_left _ L _ d d d))))

#print axioms of_matrixLift
#print axioms change

end FrameLift

end LeanProofs.IPRA.Analysis.PairedDiscriminants
