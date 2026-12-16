import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalWeightedOperatorSum
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalUnitaryScale
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalGreedyInducedMetric
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalWeightedMatrixSum

/-! # Weighted sums of rational isometries

The squared scalar estimates carry the weights. The metric contributes
only the dimension, even when the coordinate basis is not orthogonal. -/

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

variable {n : ℕ} {Γ : List (Fm PTm n)} {c F W : PTm 2} {H m N w x y D R : PTm n}

def scalarBounds (c W : PTm 2) (N w y D R : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    rationalLE (multiply (natCode (Syn.shift D))
      (multiply (inst2 c (var 0) (Syn.shift w)) (inst2 c (var 0) (Syn.shift w))))
      (natCode (pw (inst2 W (var 0) (Syn.shift y)) two*Syn.shift R)))

ipra_subst scalarBounds [Syn.shift_subst,Syn.subst_shift,subst_rationalLE,subst_multiply,subst_natCode]

theorem unitary_terms
    (sh : Γ ⊢[PRAAx] symmetric H m) (ph : Γ ⊢[PRAAx] positivePivots H m)
    (iso : Γ ⊢[PRAAx] isometries F H N m x)
    (cost : Γ ⊢[PRAAx] scalarBounds c W N w y D R) :
    Γ ⊢[PRAAx] termBounds (weightedBody c F) W H H m N (data w x m) y D (R*m) := by
  unfold termBounds
  ipra_enter [hi] with [sh,ph,iso] using [subst_symmetric,subst_positivePivots,
    subst_isometries,subst_scalarBounds,subst_data,subst_rationalLE,subst_natCode,subst_inst2,
    subst_multiply,subst_hsNormSq]
  ipra_rw [weighted_at c F _ _ _ _] using [subst_rationalLE,subst_multiply,subst_hsNormSq]
  exact rationalLE_congr (.eqRefl _) (natCode_congr (mul_assoc _ _ _))
    (hsNormSq_scaled_unitary_le sh ph (isometry_at iso hi) (cost.allOpen.wk.impE hi))

theorem unitary_sum
    (sh : Γ ⊢[PRAAx] symmetric H m) (ph : Γ ⊢[PRAAx] positivePivots H m)
    (iso : Γ ⊢[PRAAx] isometries F H N m x)
    (cost : Γ ⊢[PRAAx] scalarBounds c W N w y D R) :
    Γ ⊢[PRAAx] rationalLE (multiply (natCode D) (hsNormSq H H (weighted c F N w x m) m m))
      (natCode (pw (ap2 (sumF W) N y) two*(R*m))) :=
  weighted_sum sh ph sh ph (unitary_terms sh ph iso cost)

#print axioms unitary_sum

end LeanProofs.IPRA.Analysis.RationalMetricTraceInequalities
