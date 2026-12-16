import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSchurRead
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSchurRank
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSchurUnitarySize

/-! # Charge only the dimension retained by the right projection

Distribute the projection before invoking the Schur inequality.
Every isometry preserves the squared norm of the projector. -/

set_option autoImplicit false
set_option maxHeartbeats 840000
set_option maxRecDepth 6200

namespace LeanProofs.IPRA.Analysis.RationalMetricTraceInequalities

open_ipra
open GaussianRationalSyntheticBounds (natCode natCode_congr subst_natCode)
open RationalArgmin (rationalLE rationalLE_congr subst_rationalLE)
open RationalArithmetic (multiply subst_multiply)
open RationalIndependentColumns (isometries isometry_at subst_isometries)
open RationalMatrixAverages (data subst_data weighted weightedBody weighted_at)
open RationalSymmetricFactorization (symmetric positivePivots subst_symmetric subst_positivePivots)

variable {n : ℕ} {Γ : List (Fm PTm n)} {c F W V : PTm 2} {H m N w x y z D R : PTm n}

open RationalMatrixAlgebra (matMul subst_matMul)
open RationalMatrixTraceAndProjectors (matTrace subst_matTrace)

variable {Q r : PTm n}

theorem schur_projected_terms
    (sh : Γ ⊢[PRAAx] symmetric H m) (ph : Γ ⊢[PRAAx] positivePivots H m)
    (right : Γ ⊢[PRAAx] orthProjector H Q m) (trace : Γ ⊢[PRAAx] matTrace Q m ≐ natCode r)
    (iso : Γ ⊢[PRAAx] isometries F H N m x)
    (cost : Γ ⊢[PRAAx] schurScalars c W V N w y z D R) :
    Γ ⊢[PRAAx] schurBounds (rightBody (weightedBody c F)) W V H H m N
      (pairT (data w x m) (pairT Q m)) y z D (R*r) := by
  unfold schurBounds
  ipra_enter [hi] with [sh,ph,iso,right,trace] using [subst_symmetric,subst_positivePivots,
    subst_isometries,subst_orthProjector,subst_matTrace,subst_data,subst_rationalLE,subst_natCode,subst_inst2,
    subst_multiply,subst_hsNormSq]
  ipra_rw [right_at,weighted_at] using [subst_rationalLE,subst_multiply,subst_hsNormSq,subst_matMul]
  exact rationalLE_congr (.eqRefl _) (natCode_congr (mul_assoc _ _ _))
    (projected_term sh ph (isometry_at iso hi) right trace (cost.allOpen.wk.impE hi))

theorem schur_projected_sum
    (sh : Γ ⊢[PRAAx] symmetric H m) (ph : Γ ⊢[PRAAx] positivePivots H m)
    (right : Γ ⊢[PRAAx] orthProjector H Q m) (trace : Γ ⊢[PRAAx] matTrace Q m ≐ natCode r)
    (iso : Γ ⊢[PRAAx] isometries F H N m x)
    (cost : Γ ⊢[PRAAx] schurScalars c W V N w y z D R) :
    Γ ⊢[PRAAx] rationalLE (multiply (natCode D) (hsNormSq H H (matMul (weighted c F N w x m) Q m m m) m m))
      (natCode (ap2 (sumF W) N y*ap2 (sumF V) N z*(R*r))) :=
  rationalLE_congr (RationalAlgebra.multiply_congr (.eqRefl _)
    (hsNormSq_congr_matEq (sum_right (weightedBody c F) N (data w x m) Q m)).eqSymm)
    (.eqRefl _) (schur_sum sh ph sh ph (schur_projected_terms sh ph right trace iso cost))

#print axioms schur_projected_sum

end LeanProofs.IPRA.Analysis.RationalMetricTraceInequalities
