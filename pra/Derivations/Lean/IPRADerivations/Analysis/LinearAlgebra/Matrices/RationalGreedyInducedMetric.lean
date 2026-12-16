import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalGreedySubspaceSelection
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalInducedMetric

/-! # Two automatic estimates in greedy subspace selection

Use the Gram matrix of an independent block for the source metric.
The squared Gram error is zero, and every translate contributes its
full column count to the first moment. -/

set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 6900

namespace LeanProofs.IPRA.Analysis.RationalIndependentColumns

open_ipra
open GaussianRationalRowIndependence (transpose)
open GaussianRationalSyntheticBounds (natCode)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram metricGram_symmetric metricProjector
  matTrace matTrace_mul_cyclic matTrace_congr_matEq matTrace_id)
open RationalMetricTraceInequalities (rectMetricAdjoint isMetricIsometry)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalSymmetricFactorization (symmetric positivePivots symmetric_positive_nonzero)
open RationalPositiveDefiniteInverse (ratInv ratInv_mul_left)

variable {n : ℕ} {Γ : List (Fm PTm n)}

open RationalGreedySubspaceSelection (matAvg translateEnergyBody greedy199Param subst_greedy199Param
  matTrace_matAvg_ge inst2_translateEnergyBody)
open RationalArgmin (rationalLE subst_rationalLE rationalLE_congr reflexive transitive)
open RationalMatrixTraceAndProjectors (matSub matSub_congr_matEq matSub_self matTrace_zero
  subst_matTrace subst_metricGram)
open RationalBlockTriangular (matMul_zero_left)
open RationalMetricTraceInequalities (subst_isMetricIsometry)
open RationalPrimeValuation (subst_nonzero)
open RationalScalarDeterminantGaussianEmbedding (subst_determinant)
open RationalArithmetic (multiply)
open RationalAlgebra (multiply_congr)
open RationalDivision (multiply_zero_right)
open GaussianRationalSyntheticBounds (natCode_order subst_natCode)

theorem induced_error (G A m s c : PTm n)
    (nz : Γ ⊢[PRAAx] nonzero (determinant (metricGram G A m s) s)) :
    let H := metricGram G A m s
    let R := matMul (rectMetricAdjoint G H A m s) A s m s
    let E := matSub R (identityMat s) s s
    Γ ⊢[PRAAx] rationalLE (multiply c (matTrace (matMul E E s s s) s)) (natCode s) := by
  intro H R E
  have inv := induced_left_inverse G H A m s nz (matEq_refl _ _ _)
  have err := matEq_trans (matSub_congr_matEq inv (matEq_refl _ _ _)) (matSub_self _ _ _)
  have sq := matEq_trans (matMul_congr_left E s s s err) (matMul_zero_left s s s E)
  have z := (matTrace_congr_matEq sq).eqTrans (matTrace_zero s)
  exact rationalLE_congr ((multiply_congr (.eqRefl c) z).eqTrans (multiply_zero_right c)).eqSymm
    (.eqRefl _) (natCode_order zero s (zero_le s))

theorem translate_trace (U : PTm 2) (g G A m s y : PTm n)
    (nz : Γ ⊢[PRAAx] nonzero (determinant (metricGram G A m s) s))
    (iso : Γ ⊢[PRAAx] isMetricIsometry G (inst2 U g y) m) :
    let p := greedy199Param G (metricGram G A m s) A m s y
    Γ ⊢[PRAAx] matTrace (inst2 (translateEnergyBody U) g p) m ≐ natCode s :=
  (RationalMatrixTraceAndProjectors.matTrace_congr (inst2_translateEnergyBody U g G _ A m s y)
    (.eqRefl m)).eqTrans (energy_trace G _ _ _ _ nz (translate_gram _ _ _ _ _ iso))

def isometries (U : PTm 2) (G N m y : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    isMetricIsometry (Syn.shift G) (inst2 U (var 0) (Syn.shift y)) (Syn.shift m))

ipra_subst isometries [Syn.shift_subst,Syn.subst_shift]

theorem isometry_at {U : PTm 2} {G N m y g : PTm n}
    (h : Γ ⊢[PRAAx] isometries U G N m y) (hg : Γ ⊢[PRAAx] lt g N) :
    Γ ⊢[PRAAx] isMetricIsometry G (inst2 U g y) m := by
  ipra_elim h at g with [hg] using [isometries,subst_isMetricIsometry,subst_inst2]

theorem first_moment (U : PTm 2) (G A N m s y : PTm n)
    (nz : Γ ⊢[PRAAx] nonzero (determinant (metricGram G A m s) s))
    (hN : Γ ⊢[PRAAx] le one N) (iso : Γ ⊢[PRAAx] isometries U G N m y) :
    let p := greedy199Param G (metricGram G A m s) A m s y
    Γ ⊢[PRAAx] rationalLE (natCode s) (matTrace (matAvg (translateEnergyBody U) N p m) m) := by
  intro p
  apply matTrace_matAvg_ge _ _ _ _ _ hN
  unfold p
  ipra_enter [hg] with [nz,iso] using
    [subst_nonzero,subst_determinant,subst_metricGram,subst_isometries,subst_rationalLE,
      subst_natCode,subst_matTrace,subst_inst2,subst_greedy199Param]
  exact rationalLE_congr (.eqRefl _) (translate_trace U _ _ _ _ _ _ nz (isometry_at iso hg)).eqSymm
    (reflexive _)

#print axioms induced_error
#print axioms first_moment

theorem translate_projector (U : PTm 2) (g G A m s y : PTm n)
    (nz : Γ ⊢[PRAAx] nonzero (determinant (metricGram G A m s) s))
    (iso : Γ ⊢[PRAAx] isMetricIsometry G (inst2 U g y) m) :
    let p := greedy199Param G (metricGram G A m s) A m s y
    let W := matMul (inst2 U g y) A m m s
    Γ ⊢[PRAAx] matEq (inst2 (translateEnergyBody U) g p) (metricProjector G W m s) m m := by
  intro p W
  have eq := RationalPositiveDefiniteInverse.ratInv_congr_matEq
    (matEq_symm (translate_gram G _ A m s iso)) nz
  refine matEq_trans (matEq_of_eq (inst2_translateEnergyBody U g G _ A m s y)) ?_
  refine matEq_trans ?_ (induced_projector G W m s)
  exact matMul_congr_right W m s m (matMul_congr_left G s m m
    (matMul_congr_left (transpose W m s) s s m eq))

#print axioms translate_projector

end LeanProofs.IPRA.Analysis.RationalIndependentColumns
