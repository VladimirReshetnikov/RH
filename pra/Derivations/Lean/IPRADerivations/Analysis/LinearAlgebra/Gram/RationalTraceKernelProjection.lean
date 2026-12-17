import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceKernelInverse
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceCommonProjection

/-! # Construct the projection shared by the two plane motions -/

set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.Analysis

open_ipra
open GaussianRationalSyntheticBounds (natCode)
open RationalBlockAlgebraDeterminant (isBlockAlgMat)
open RationalDeterminantPrimeIntegral (integerMatrix)
open RationalInnerInverse (kernel kernel_zero agrees)
open RationalIntegralPlane
open RationalKernelGram (sameRestriction)
open RationalLiftChainExchange (metricGram_congr_matEq metricGram_right_factor)
open RationalLocalInversion (scaleMat)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram)
open RationalStarAlgebraTraceForm (traceForm isCommRatAlg)
open RationalSymmetricFactorization (symmetric positivePivots)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {H J D B O L W b p h m : PTm n}

/-- Transfer both forms and coordinates along a factorization on a kernel. -/
theorem RationalKernelGram.of_factor
    (factor : Γ ⊢[PRAAx] matEq (matMul D (kernel L h m) b m m)
      (matMul B (matMul W (kernel L h m) p m m) b p m) b m)
    (gram : Γ ⊢[PRAAx] matEq (metricGram H B b p) J p p)
    (inv : Γ ⊢[PRAAx] matEq (matMul O B p b p) (identityMat p) p p) :
    Γ ⊢[PRAAx] sameRestriction (metricGram H D b m) (metricGram J W p m) L h m ⋏
      agrees W (matMul O D p b m) L p h m := by
  let K := kernel L h m
  let Y := matMul W K p m m
  refine .andI (matEq_trans (matEq_symm (metricGram_right_factor H D K b m m)) ?_) (matEq_symm ?_)
  · refine matEq_trans (metricGram_congr_matEq (matEq_refl H b b) factor) ?_
    exact matEq_trans (metricGram_right_factor H B Y b p m)
      (matEq_trans (metricGram_congr_matEq gram (matEq_refl Y p m))
        (metricGram_right_factor J W K p m m))
  exact matEq_trans (matMul_assoc O D K p b m m) (matEq_trans (matMul_congr_right O p b m factor)
    (matEq_trans (matEq_symm (matMul_assoc O B Y p b p m))
      (matEq_trans (matMul_congr_left Y p p m inv) (matMul_id_left Y p m))))

namespace PairedDiscriminants.FrameModel

variable {z : FrameModel n} {g t u E a T P N : PTm n}

theorem compute_projection (chart : z.chart = coordinates P N g t h)
    (rank : Γ ⊢[PRAAx] le one g) (size : Γ ⊢[PRAAx] u ≐ g+one+(t+t))
    (comm : Γ ⊢[PRAAx] isCommRatAlg E a h) (hn : Γ ⊢[PRAAx] le one N)
    (st : Γ ⊢[PRAAx] symmetric T h) (pt : Γ ⊢[PRAAx] positivePivots T h)
    (alg : Γ ⊢[PRAAx] isBlockAlgMat E a one one h P)
    (norm : Γ ⊢[PRAAx] matEq (metricGram T P h h) (scaleMat (natCode N) T h h) h h) :
    let k := monus g one*h
    let F := retainedForm N k h
    let J := traceForm T F g h
    let O := retractPositive P k h
    let W := retain k h (t*h+t*h)
    Γ ⊢[PRAAx] isBlockAlgMat E a g g h F ⋏ integerMatrix F (g*h) ⋏
      isBlockAlgMat E a g (g+one) h O ⋏ symmetric J (g*h) ⋏ positivePivots J (g*h) ⋏
      z.sharedProjection W (TracePair.bordered T N g h) J O g u h (g*h) := by
  intro k F J O W
  have dim : Γ ⊢[PRAAx] u*h ≐ g*h+h+(t*h+t*h) := by ipra_rw [size]; ipra_ring
  have data := retract_positive rank comm hn st pt alg norm
  ipra_rcases data as ⟨lin,int,map,sym,pos,inv⟩
  refine .andI lin (.andI int (.andI map (.andI sym (.andI pos ?_))))
  unfold sharedProjection original
  rw [chart]
  have rows := retain_on_kernel (P := P) (N := N) rank dim (kernel_zero _ h (u*h))
  exact .andI rows.andE₁ (RationalKernelGram.of_factor rows.andE₂ (include_metric rank norm) inv)

#print axioms compute_projection
#print axioms RationalKernelGram.of_factor

end PairedDiscriminants.FrameModel

end LeanProofs.IPRA.Analysis
