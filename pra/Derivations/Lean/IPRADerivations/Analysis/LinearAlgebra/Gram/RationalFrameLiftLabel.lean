import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameLiftAction
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameReductionDifference
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameFactorAllowed

/-! # Compare the frame reductions of two individually specified lifts -/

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

def matrixLift (W G R X A M q : PTm n) :=
  nonzero (determinant X q) ⋏ integerMatrix X q ⋏ integerMatrix (ratInv X q) q ⋏
    integerMatrix A q ⋏ matEq X (matAdd R (scaleMat (natCode M) A q q) q q) q q ⋏
    matEq (metricGram W X q q) G q q

def frameQuotient (D X A B Z q t : PTm n) :=
  matSub (matMul (matAdd A (matMul D X q q q) q q) Z q q t) (matMul B Z q q t) q t

ipra_subst matrixLift [subst_nonzero,subst_determinant,subst_integerMatrix,subst_ratInv,
  subst_matEq,subst_matAdd,subst_scaleMat,subst_natCode,subst_metricGram]
ipra_subst frameQuotient [subst_matSub,subst_matMul,subst_matAdd]

theorem frame_quotient (l : Γ ⊢[PRAAx] special W L D M q)
    (x : Γ ⊢[PRAAx] matrixLift W G R X A M q) (y : Γ ⊢[PRAAx] matrixLift W H S Y B M q)
    (z : Γ ⊢[PRAAx] integerRect Z q t)
    (fix : Γ ⊢[PRAAx] matEq (matMul E Z q q t) Z q t)
    (fac : Γ ⊢[PRAAx] matEq (matMul (matMul L X q q q) E q q q) Y q q) :
    let Q := frameQuotient D X A B Z q t
    Γ ⊢[PRAAx] integerRect Q q t ⋏
      matEq (matSub (matMul S Z q q t) (matMul R Z q q t) q t) (scaleMat (natCode M) Q q t) q t := by
  unfold matrixLift at x y
  ipra_rcases x as ⟨_,ix,_,ia,hx,_⟩
  ipra_rcases y as ⟨_,_,_,ib,hy,_⟩
  refine .andI (integer_add (integer_mul (integer_add ia (integer_mul l.andE₁ ix)) z)
    (integer_neg (integer_mul ib z))) ?_
  refine reduction_difference (lift_columns Z t (lift_action l hx)) (lift_columns Z t hy) ?_
  exact matEq_trans (matMul_congr_right _ q q t (matEq_symm fix))
    (matEq_trans (matEq_symm (matMul_assoc _ E Z q q q t)) (matMul_congr_left Z q q t fac))

#print axioms frame_quotient

end LeanProofs.IPRA.Analysis.RationalSplitColumn
