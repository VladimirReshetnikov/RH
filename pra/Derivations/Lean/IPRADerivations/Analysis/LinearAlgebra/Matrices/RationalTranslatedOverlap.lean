import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRestrictedAverage
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalInducedMetric

/-! # A common isometry preserves the overlap of two blocks -/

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

open RationalMatrixTraceAndProjectors (matTrace_mul_cyclic)
open RationalMetricTraceInequalities (hsNormSq hsNormSq_right_projector_le rectMetricAdjoint_invol)
open private matMul_congr_matEq from
  IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMetricTraceInequalities
open RationalMetricTraceInequalities (isMetricIsometry)
open RationalIndependentColumns (induced_left_inverse)
open RationalMatrixAverages (test)
open RationalGreedySubspaceSelection (greedy199Param translateEnergyBody)

theorem cross_isometry (H X Y s : PTm n) {G V m : PTm n}
    (gs : Γ ⊢[PRAAx] symmetric G m) (gp : Γ ⊢[PRAAx] positivePivots G m)
    (iso : Γ ⊢[PRAAx] isMetricIsometry G V m) :
    Γ ⊢[PRAAx] matEq
      (matMul (rectMetricAdjoint G H (matMul V X m m s) m s) (matMul V Y m m s) s m s)
      (matMul (rectMetricAdjoint G H X m s) Y s m s) s s := by
  let D := rectMetricAdjoint G H X m s
  let E := rectMetricAdjoint G G V m m
  have gn := symmetric_positive_nonzero G m gs gp
  have inv := induced_left_inverse G G V m m gn iso
  have eq := matEq_trans (matEq_symm (matMul_assoc E V Y m m m s))
    (matEq_trans (matMul_congr_left Y m m s inv) (matMul_id_left Y m s))
  refine matEq_trans (matMul_congr_left _ s m s (rectMetricAdjoint_mul G G H V X m m s gn)) ?_
  exact matEq_trans (matMul_assoc D E _ s m m s) (matMul_congr_right D s m s eq)

theorem common_translate (X Y : PTm n) {G H V m s : PTm n}
    (gs : Γ ⊢[PRAAx] symmetric G m) (gp : Γ ⊢[PRAAx] positivePivots G m)
    (hs : Γ ⊢[PRAAx] symmetric H s) (hp : Γ ⊢[PRAAx] positivePivots H s)
    (iso : Γ ⊢[PRAAx] isMetricIsometry G V m) :
    Γ ⊢[PRAAx] overlap G H (matMul V X m m s) (matMul V Y m m s) m s ≐ overlap G H X Y m s :=
  (overlap_eq _ _ gs gp hs hp).eqTrans ((hsNormSq_congr_matEq
    (cross_isometry H X Y s gs gp iso)).eqTrans (overlap_eq X Y gs gp hs hp).eqSymm)

theorem overlap_row (U : PTm 2) (A : PTm n) {G H m s i j k y : PTm n}
    (gs : Γ ⊢[PRAAx] symmetric G m) (gp : Γ ⊢[PRAAx] positivePivots G m)
    (hs : Γ ⊢[PRAAx] symmetric H s) (hp : Γ ⊢[PRAAx] positivePivots H s)
    (iso : Γ ⊢[PRAAx] isMetricIsometry G (inst2 U i y) m)
    (mul : Γ ⊢[PRAAx] matEq (inst2 U k y) (matMul (inst2 U i y) (inst2 U j y) m m m) m m) :
    let F := translateEnergyBody U
    let z := greedy199Param G H A m s y
    Γ ⊢[PRAAx] test (inst2 F i z) (inst2 F k z) m ≐ test (energy G H A m s) (inst2 F j z) m := by
  intro F z
  let V := inst2 U i y
  let W := inst2 U j y
  have eq := matEq_trans (matMul_congr_left A m m s mul) (matMul_assoc V W A m m m s)
  have ev (g : PTm n) : Γ ⊢[PRAAx] matEq (inst2 F g z)
      (energy G H (matMul (inst2 U g y) A m m s) m s) m m :=
    matEq_of_eq (RationalGreedySubspaceSelection.inst2_translateEnergyBody U g G H A m s y)
  refine (test_congr (ev i) (matEq_trans (ev k) (energy_congr eq))).eqTrans ?_
  exact (common_translate A (matMul W A m m s) gs gp hs hp iso).eqTrans
    (test_congr (matEq_refl _ m m) (matEq_symm (ev j)))

#print axioms overlap_row

end LeanProofs.IPRA.Analysis.RationalProjectedEnergy
