import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalProjectedGram
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalWeightedCompression

/-! # Discarded mass from a weighted character sum and a weighted error -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 6400

namespace LeanProofs.IPRA.Analysis.RationalProjectedEnergy

open_ipra
open GaussianRationalSyntheticBounds (natCode subst_natCode natCode_nonnegative)
open RationalArgmin (rationalLE subst_rationalLE rationalLE_congr transitive)
open RationalArithmetic (multiply subst_multiply multiply_monotone)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matTrace matSub subst_matSub subst_matTrace matTrace_congr_matEq)
open RationalSymmetricFactorization (symmetric positivePivots subst_symmetric subst_positivePivots
  symmetric_positive_nonzero)
open RationalMetricTraceInequalities (orthProjector subst_orthProjector selfAdjoint subst_selfAdjoint
  selfAdjoint_id rectMetricAdjoint subst_rectMetricAdjoint matrix_greedy_energy_upper)

variable {n : ℕ} {Γ : List (Fm PTm n)}

open RationalMetricTraceInequalities (selfAdjoint_mul_adjoint_left rectMetricAdjoint_mul
  hsNormSq_congr_matEq hsNormSq_left_projector_le)
open RationalMatrixTraceAndProjectors (metricAdjoint_eq_of_self_adjoint)
open RationalMetricTraceInequalities (orthProjector_complement)
open RationalBlockTriangular (matAdd matAdd_congr_matEq matAdd_assoc matAdd_comm)
open RationalMatrixTraceAndProjectors (matAdd_sub_cancel)
open RationalMatrixAverages (weighted weightedTrace weightedDefect weighted_trace weighted_compression)
open RationalAlgebra (multiply_congr)

theorem discarded_of_sums (c U B : PTm 2) {G H P A m s b N w x y : PTm n}
    (gs : Γ ⊢[PRAAx] symmetric G m) (gp : Γ ⊢[PRAAx] positivePivots G m)
    (hs : Γ ⊢[PRAAx] symmetric H s) (hp : Γ ⊢[PRAAx] positivePivots H s)
    (pr : Γ ⊢[PRAAx] orthProjector G P m) (hb : Γ ⊢[PRAAx] le one b)
    (sum : Γ ⊢[PRAAx] matEq (matSub (identityMat m) P m m) (weighted c U N w x m) m m)
    (tr : Γ ⊢[PRAAx] rationalLE (multiply (natCode (pw b (num 4))) (weightedTrace c B N w y s))
      (natCode s))
    (err : Γ ⊢[PRAAx] smallError H
      (weightedDefect c U B (rectMetricAdjoint G H A m s) A s m N w x y) s b) :
    Γ ⊢[PRAAx] discardedBound G H P A m s (pw b (num 4)) (two*s) := by
  have eq := matEq_trans (lost_compression H A s gs gp pr sum)
    (weighted_compression c U B _ A s m N w x y)
  have model : Γ ⊢[PRAAx] smallTrace (weighted c B N w y s) s b :=
    rationalLE_congr (multiply_congr (.eqRefl _) (weighted_trace c B N w y s).eqSymm) (.eqRefl _) tr
  exact trace_comparison hs hp hb eq model err

#print axioms discarded_of_sums

end LeanProofs.IPRA.Analysis.RationalProjectedEnergy
