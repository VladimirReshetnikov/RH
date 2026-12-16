import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameLiftLabel

/-! # Recover the increment of a pair of individual lifts -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalSplitColumn

open_ipra
open GaussianRationalSyntheticBounds (natCode subst_natCode)
open RationalBlockTriangular (matAdd subst_matAdd zeroMat subst_zeroMat)
open RationalLocalInversion (scaleMat subst_scaleMat)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram subst_metricGram)

variable {n : ℕ} {Γ : List (Fm PTm n)}

open RationalDeterminantPrimeIntegral (integerMatrix subst_integerMatrix)
open RationalIntegralBlocks (integer_mul integer_neg integer_add)
open RationalMatrixTraceAndProjectors (matSub subst_matSub)
open RationalPositiveDefiniteInverse (ratInv subst_ratInv ratInv_mul_left)
open RationalPrimeValuation (nonzero subst_nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant subst_determinant)

variable {W G H L X Y D A B M q p b : PTm n}

open RationalIntegralBlocks (integerRect subst_integerRect)
open RationalBlockTriangular (matAdd_congr_matEq)
open RationalMetricPairing (difference_of_common_reduction)

variable {R S Z t E : PTm n}

theorem pair_of_reductions
    (x : Γ ⊢[PRAAx] matrixLift W G R X A M q)
    (y : Γ ⊢[PRAAx] matrixLift W H S Y B M q)
    (same : Γ ⊢[PRAAx] matEq R S q q) :
    Γ ⊢[PRAAx] liftedPair W G H X Y (matSub B A q q) M q := by
  unfold matrixLift at x y
  ipra_rcases x as ⟨nz,ix,inv,ia,hx,gx⟩
  ipra_rcases y as ⟨_,_,_,ib,hy,gy⟩
  have lhs := matEq_trans hx (matAdd_congr_matEq same (matEq_refl _ q q))
  exact .andI nz (.andI ix (.andI inv (.andI (integer_add ib (integer_neg ia))
    (.andI (matEq_symm (difference_of_common_reduction X Y S A B q M lhs hy)) (.andI gx gy)))))

#print axioms pair_of_reductions

end LeanProofs.IPRA.Analysis.RationalSplitColumn
