import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalUnitarySize
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSchurOperatorSum

/-! # Schur estimate for linear combinations of isometries

Use a scalar product estimate for each coefficient. After summing,
only the total forward and reverse weights and the dimension remain. -/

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

def schurScalars (c W V : PTm 2) (N w y z D R : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    rationalLE (multiply (natCode (Syn.shift D))
      (multiply (inst2 c (var 0) (Syn.shift w)) (inst2 c (var 0) (Syn.shift w))))
      (natCode (inst2 W (var 0) (Syn.shift y)*inst2 V (var 0) (Syn.shift z)*Syn.shift R)))

ipra_subst schurScalars [Syn.shift_subst,Syn.subst_shift,subst_rationalLE,subst_multiply,subst_natCode]

theorem schur_unitary_terms
    (sh : Γ ⊢[PRAAx] symmetric H m) (ph : Γ ⊢[PRAAx] positivePivots H m)
    (iso : Γ ⊢[PRAAx] isometries F H N m x)
    (cost : Γ ⊢[PRAAx] schurScalars c W V N w y z D R) :
    Γ ⊢[PRAAx] schurBounds (weightedBody c F) W V H H m N (data w x m) y z D (R*m) := by
  unfold schurBounds
  ipra_enter [hi] with [sh,ph,iso] using [subst_symmetric,subst_positivePivots,
    subst_isometries,subst_schurScalars,subst_data,subst_rationalLE,subst_natCode,subst_inst2,
    subst_multiply,subst_hsNormSq]
  ipra_rw [weighted_at c F _ _ _ _] using [subst_rationalLE,subst_multiply,subst_hsNormSq]
  exact rationalLE_congr (.eqRefl _) (natCode_congr (mul_assoc _ _ _))
    (hsNormSq_scaled_unitary_le sh ph (isometry_at iso hi) (cost.allOpen.wk.impE hi))

theorem schur_unitary_sum
    (sh : Γ ⊢[PRAAx] symmetric H m) (ph : Γ ⊢[PRAAx] positivePivots H m)
    (iso : Γ ⊢[PRAAx] isometries F H N m x)
    (cost : Γ ⊢[PRAAx] schurScalars c W V N w y z D R) :
    Γ ⊢[PRAAx] rationalLE (multiply (natCode D) (hsNormSq H H (weighted c F N w x m) m m))
      (natCode (ap2 (sumF W) N y*ap2 (sumF V) N z*(R*m))) :=
  schur_sum sh ph sh ph (schur_unitary_terms sh ph iso cost)

#print axioms schur_unitary_sum

end LeanProofs.IPRA.Analysis.RationalMetricTraceInequalities
