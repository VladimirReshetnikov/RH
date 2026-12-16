import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalEichlerStabilizer
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalEichlerHalf

/-! # Trace-one scalars give integral moves fixing a reference frame -/

set_option autoImplicit false
set_option maxHeartbeats 750000

namespace LeanProofs.IPRA.Analysis.RationalSplitColumn

open_ipra
open GaussianRationalRowIndependence (transpose subst_transpose)
open RationalBlockTriangular (matAdd matAdd_comm matAdd_assoc matAdd_congr_matEq
  subst_matAdd)
open RationalLocalOptimalCarry (transpose_matMul transpose_transpose transpose_congr_matEq)
open RationalLocalExceptional (matMul_add_left matMul_add_right)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub subst_matSub matAdd_sub_cancel
  matSub_congr_matEq matMul_sub_right matMul_sub_left transpose_matAdd transpose_matSub
  metricGram subst_metricGram)
open RationalLiftChainExchange (metricGram_right_factor metricGram_congr_matEq)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {G H A B C D E F J K R S U V X Y b p t : PTm n}
open GaussianRationalSyntheticBounds (natCode subst_natCode)
open RationalArgmin (rationalEq subst_rationalEq)
open RationalDeterminantPrimeIntegral (integerMatrix subst_integerMatrix)
open RationalGaussianEmbedding (scalarOne subst_scalarOne)
open RationalIntegralBlocks (integerRect subst_integerRect)
open RationalLocalInversion (scaleMat subst_scaleMat scaleMat_mul_left scaleMat_mul_right)
open RationalScalarDeterminantGaussianEmbedding (determinant subst_determinant)

variable {M : PTm n}
open RationalBlockTriangular (zeroMat subst_zeroMat matEq_vcatMat matMul_zero_right matMul_zero_left
  matAdd_zero_right)
open RationalMatrixTraceAndProjectors (matSub_zero_right)
open RationalLocalInversion (scaleMat_eq_mul_left)
open RationalMetricPairing (shiftLift subst_shiftLift)
open RationalMetricPairing (GramFamily shift_eq)
open RationalMatrixTraceAndProjectors (matSub_self)

variable {L P Q T N x y s r h u q : PTm n} {W : GramFamily}
open RationalStarAlgebraTraceForm (isStarAlg basisTraceGram regRep algStar blockMetric traceForm)
open RationalBlockAlgebraDeterminant (isBlockAlgMat)

theorem trace_frame {a v Z c : PTm n} (M R : PTm n)
    (star : Γ ⊢[PRAAx] isStarAlg E a C h)
    (hz : Γ ⊢[PRAAx] isBlockAlgMat E a v v h Z)
    (hg : Γ ⊢[PRAAx] matEq G (traceForm (basisTraceGram E C h) Z v h) (v*h) (v*h))
    (sym : Γ ⊢[PRAAx] matEq (transpose G (v*h) (v*h)) G (v*h) (v*h))
    (tr : Γ ⊢[PRAAx] matEq (matAdd (algStar C h c) c h one) a h one)
    (ig : Γ ⊢[PRAAx] integerMatrix G (v*h))
    (ic : Γ ⊢[PRAAx] integerMatrix (regRep E h c) h)
    (recov : Γ ⊢[PRAAx] W.recovered N x y)
    (il : Γ ⊢[PRAAx] integerRect L (v*h) (inst1 W.ambient x*h))
    (orth : Γ ⊢[PRAAx] matEq (matMul (dual G T (v*h) s)
      (extend L (inst1 W.columns x) (v*h) (inst1 W.ambient x) (inst1 W.width x) h)
      s (v*h) (inst1 W.width x*h)) (zeroMat s (inst1 W.width x*h)) s (inst1 W.width x*h)) :
    let b := v*h
    let H := matMul G (blockMetric (regRep E h c) v h) b b b
    Γ ⊢[PRAAx] fixed G H (expanded W L b N h x y) M R T (N*h) b s := by
  have split := trace_half star hz hg sym tr ig ic
  exact expanded_fixed M R split.andE₂ ig split.andE₁ recov il orth

#print axioms trace_frame

end LeanProofs.IPRA.Analysis.RationalSplitColumn
