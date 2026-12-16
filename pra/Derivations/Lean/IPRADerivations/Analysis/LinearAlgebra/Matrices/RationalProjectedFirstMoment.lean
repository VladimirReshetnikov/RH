import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalGreedyBlockMoments
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTargetAverage

/-! # First moment and support of translated projected maps -/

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
open RationalGreedySubspaceSelection (matAvg subst_matAvg translateEnergyBody greedy199Param
  subst_greedy199Param inst2_translateEnergyBody)

open RationalIndependentColumns (isometries subst_isometries isometry_at inside)
open RationalGreedySubspaceSelection (matTrace_matAvg_ge)
open RationalMetricTraceInequalities (isMetricIsometry hsNormSq_unitary_left subst_hsNormSq)
open RationalArgmin (reflexive)

theorem trace_translate (U : PTm 2) (H A s : PTm n) {G m g y : PTm n}
    (iso : Γ ⊢[PRAAx] isMetricIsometry G (inst2 U g y) m) :
    Γ ⊢[PRAAx] matTrace (inst2 (translateEnergyBody U) g (greedy199Param G H A m s y)) m ≐
      hsNormSq G H A m s :=
  (matTrace_congr_matEq (matEq_of_eq (inst2_translateEnergyBody U g G H A m s y))).eqTrans
    ((matTrace_mul_cyclic _ _ m s).eqTrans (hsNormSq_unitary_left G H _ A m s iso))

theorem first_bound (U : PTm 2) (H A s : PTm n) {G N m y : PTm n}
    (hN : Γ ⊢[PRAAx] le one N) (iso : Γ ⊢[PRAAx] isometries U G N m y) :
    Γ ⊢[PRAAx] rationalLE (hsNormSq G H A m s) (matTrace (meanEnergy U G H A N m s y) m) := by
  apply matTrace_matAvg_ge _ _ _ _ _ hN
  ipra_enter [hg] with [iso] using [subst_isometries,subst_hsNormSq,subst_rationalLE,
    subst_matTrace,subst_inst2,subst_greedy199Param]
  exact rationalLE_congr (.eqRefl _) (trace_translate U _ _ _ (isometry_at iso hg)).eqSymm (reflexive _)

theorem translate_fixed (A s : PTm n) {G P V m : PTm n}
    (pr : Γ ⊢[PRAAx] orthProjector G P m)
    (comm : Γ ⊢[PRAAx] matEq (matMul P V m m m) (matMul V P m m m) m m) :
    let W := matMul V (matMul P A m m s) m m s
    Γ ⊢[PRAAx] matEq (matMul P W m m s) W m s := by
  intro W
  have fix := matEq_trans (matEq_symm (matMul_assoc P P A m m m s))
    (matMul_congr_left A m m s pr.andE₁)
  refine matEq_trans (matEq_symm (matMul_assoc P V _ m m m s)) ?_
  refine matEq_trans (matMul_congr_left _ m m s comm) ?_
  exact matEq_trans (matMul_assoc V P _ m m m s) (matMul_congr_right V m m s fix)

theorem projected_inside (U : PTm 2) (A s : PTm n) {G P N m y : PTm n}
    (pr : Γ ⊢[PRAAx] orthProjector G P m) (h : Γ ⊢[PRAAx] preserves U P N m y) :
    Γ ⊢[PRAAx] inside U P (matMul P A m m s) N m s y := by
  unfold inside
  ipra_enter [hg] with [pr,h] using [subst_orthProjector,subst_preserves,subst_matEq,subst_matMul,subst_inst2]
  exact translate_fixed _ _ pr (preserves_at h hg)

#print axioms first_bound
#print axioms projected_inside

end LeanProofs.IPRA.Analysis.RationalProjectedEnergy
