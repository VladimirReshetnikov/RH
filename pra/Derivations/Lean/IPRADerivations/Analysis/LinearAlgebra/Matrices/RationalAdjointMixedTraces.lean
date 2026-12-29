import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalAdjointPowers
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMixedTraces
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalProjectionProduct
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSelfAdjointPowers
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixTraceTactic

/-! # Mixed trace tests pass to a scaled adjoint

The self-adjoint test U gives tr(SU) = δ tr(TU). At degree j
both traces acquire the same factor δʲ. There is no restriction
on δ and the test need not commute with T. -/

set_option autoImplicit false
set_option maxHeartbeats 820000
set_option maxRecDepth 19000

namespace LeanProofs.IPRA.Analysis

open_ipra
open GaussianRationalRowIndependence (transpose)
open RationalAlgebra (multiply_congr)
open RationalArgmin (subst_rationalEq)
open RationalArithmetic (multiply)
open RationalDivision (multiply_rationalEq_congr rationalEq_refl rationalEq_of_eq)
open RationalMatrixAlgebra
open RationalMatrixScaling (scaleMat)
open RationalMatrixTraceAndProjectors (matTrace matTrace_scale matTrace_transpose matTrace_mul_cyclic
  matTrace_congr_matEq)
open RationalPositiveDefiniteInverse (ratInv ratInv_mul_left ratInv_mul_right)
open RationalSymmetricFactorization (symmetric positivePivots subst_symmetric subst_positivePivots
  symmetric_positive_nonzero)

variable {n : ℕ} {Γ : List (Fm PTm n)} {G A T S U V P Q δ m N K : PTm n}

namespace RationalMetricTraceInequalities

theorem scaledAdjoint_trace (gs : Γ ⊢[PRAAx] symmetric G m)
    (gp : Γ ⊢[PRAAx] positivePivots G m) (hu : Γ ⊢[PRAAx] selfAdjoint G U m)
    (adj : Γ ⊢[PRAAx] scaledAdjoint G T S δ m) :
    Γ ⊢[PRAAx] matTrace (matMul S U m m m) m ≐ multiply δ (matTrace (matMul T U m m m) m) := by
  have nz := symmetric_positive_nonzero _ _ gs gp
  let C := matMul G (matMul (matMul S U m m m) (ratInv G m) m m m) m m m
  have tr : Γ ⊢[PRAAx] matTrace C m ≐ matTrace (matMul S U m m m) m := by
    unfold C
    ipra_mat_trace [ratInv_mul_left G m nz]
  have e : Γ ⊢[PRAAx] matEq C (scaleMat δ (transpose (matMul U T m m m) m m) m m) m m := by
    unfold C
    unfold selfAdjoint at hu
    unfold scaledAdjoint at adj
    ipra_mat_expr [adj,hu,ratInv_mul_right G m nz]
  exact ipra_chain [← tr, matTrace_congr_matEq e, matTrace_scale _ _ _,
    multiply_congr (.eqRefl _) ((matTrace_transpose _ _).eqTrans (matTrace_mul_cyclic _ _ _ _))]

#print axioms scaledAdjoint_trace

end RationalMetricTraceInequalities

open RationalMetricTraceInequalities (selfAdjoint subst_selfAdjoint selfAdjoint_product selfAdjoint_power
  scaledAdjoint subst_scaledAdjoint scaledAdjoint_power scaledAdjoint_trace)

namespace RationalCyclicAction

theorem sameProjectedTraces_adjoint
    (gs : Γ ⊢[PRAAx] symmetric G m) (gp : Γ ⊢[PRAAx] positivePivots G m)
    (hu : Γ ⊢[PRAAx] selfAdjoint G U m) (hv : Γ ⊢[PRAAx] selfAdjoint G V m)
    (adj : Γ ⊢[PRAAx] scaledAdjoint G T S δ m)
    (h : Γ ⊢[PRAAx] sameProjectedTraces T U m T V m K) :
    Γ ⊢[PRAAx] sameProjectedTraces S U m S V m K := by
  unfold sameProjectedTraces
  ipra_enter [hj] with [gs,gp,hu,hv,adj,h] using [subst_rationalEq,subst_projectedTrace,
    subst_symmetric,subst_positivePivots,subst_selfAdjoint,subst_scaledAdjoint,subst_sameProjectedTraces]
  ipra_scope j _ _
  have a := scaledAdjoint_power (succ j) adj
  apply rationalEq_of_eq
  exact ipra_chain [scaledAdjoint_trace gs gp hu a,
    multiply_rationalEq_congr (rationalEq_refl _) (projected_at h hj),
    ← scaledAdjoint_trace gs gp hv a]

#print axioms sameProjectedTraces_adjoint

end RationalCyclicAction

namespace RationalEqualizerTrace

open RationalCyclicAction (commutes subst_commutes commute_power subst_power subst_sameProjectedTraces
  sameProjectedTraces_adjoint)

theorem mixedTests_adjoint
    (gs : Γ ⊢[PRAAx] symmetric G m) (gp : Γ ⊢[PRAAx] positivePivots G m)
    (ha : Γ ⊢[PRAAx] selfAdjoint G A m)
    (hp : Γ ⊢[PRAAx] selfAdjoint G P m) (hq : Γ ⊢[PRAAx] selfAdjoint G Q m)
    (pa : Γ ⊢[PRAAx] commutes P A m) (qa : Γ ⊢[PRAAx] commutes Q A m)
    (adj : Γ ⊢[PRAAx] scaledAdjoint G T S δ m)
    (h : Γ ⊢[PRAAx] mixedTests A T P Q m N K) :
    Γ ⊢[PRAAx] mixedTests A S P Q m N K := by
  unfold mixedTests
  ipra_enter [hi] with [gs,gp,ha,hp,hq,pa,qa,adj,h] using [subst_sameProjectedTraces,subst_matMul,
    subst_power,subst_symmetric,subst_positivePivots,subst_selfAdjoint,subst_commutes,subst_scaledAdjoint,
    subst_mixedTests]
  ipra_scope i _ _
  have a := selfAdjoint_power i ha
  exact sameProjectedTraces_adjoint gs gp (selfAdjoint_product hp a (commute_power i pa))
    (selfAdjoint_product hq a (commute_power i qa)) adj (mixedTests_at h hi)

#print axioms mixedTests_adjoint

end RationalEqualizerTrace

end LeanProofs.IPRA.Analysis
