import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalGreedyInducedMetric
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSelectedRange

/-! # Dimension and first moment for a block of isometric translates -/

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
open RationalGreedySubspaceSelection (projector_complement_rank greedy_199_200_subspace_selection
  translateBlockBody greedyRank)
open RationalMetricTraceInequalities (orthProjector orthProjector_metricProjector)
open RationalMatrixTraceAndProjectors (metricProjector_trace)
open RationalDivision (subtract rationalEq_of_eq rationalEq_trans rationalEq_recode add_zero_left
  add_zero_right add_subtract_cancel)
open RationalOrthogonalBasis (rationalLE_of_rationalEq)
open RationalArithmetic (multiply_monotone)
open GaussianRationalSyntheticBounds (add_monotone natCode_nonnegative natCode_multiply)
open RootFreeGreedyRank (greedyStepCount199 logEnough199)

def inside (U : PTm 2) (P A N m s y : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    let W := matMul (inst2 U (var 0) (Syn.shift y)) (Syn.shift A) (Syn.shift m) (Syn.shift m) (Syn.shift s)
    matEq (matMul (Syn.shift P) W (Syn.shift m) (Syn.shift m) (Syn.shift s))
      W (Syn.shift m) (Syn.shift s))

ipra_subst inside [Syn.shift_subst,Syn.subst_shift]

theorem inside_at {U : PTm 2} {P A N m s y g : PTm n}
    (h : Γ ⊢[PRAAx] inside U P A N m s y) (hg : Γ ⊢[PRAAx] lt g N) :
    let W := matMul (inst2 U g y) A m m s
    Γ ⊢[PRAAx] matEq (matMul P W m m s) W m s := by
  ipra_elim h at g with [hg] using [inside,subst_matEq,subst_matMul,subst_inst2]

theorem ambient_bound (G P W m s v : PTm n)
    (sym : Γ ⊢[PRAAx] symmetric G m) (piv : Γ ⊢[PRAAx] positivePivots G m)
    (pr : Γ ⊢[PRAAx] orthProjector G P m)
    (tr : Γ ⊢[PRAAx] RationalArgmin.rationalEq (matTrace P m) (natCode v))
    (nz : Γ ⊢[PRAAx] nonzero (determinant (metricGram G W m s) s))
    (fix : Γ ⊢[PRAAx] matEq (matMul P W m m s) W m s) :
    Γ ⊢[PRAAx] le s v := by
  have keep := fixes_product G (fixes_right_mul (transpose W m s) m (fixes_right_mul
    (ratInv (metricGram G W m s) s) s fix))
  ipra_rcases projector_complement_rank G P (metricProjector G W m s) v s m sym piv pr
    (orthProjector_metricProjector _ _ _ _ sym nz) keep tr
    (rationalEq_of_eq (metricProjector_trace _ _ _ _ nz)) as ⟨_,_,_,_,_,size,_⟩
  exact size

theorem translated_dimension (U : PTm 2) (G P A N m s v y : PTm n)
    (sym : Γ ⊢[PRAAx] symmetric G m) (piv : Γ ⊢[PRAAx] positivePivots G m)
    (pr : Γ ⊢[PRAAx] orthProjector G P m)
    (tr : Γ ⊢[PRAAx] RationalArgmin.rationalEq (matTrace P m) (natCode v))
    (pos : Γ ⊢[PRAAx] positivePivots (metricGram G A m s) s)
    (hN : Γ ⊢[PRAAx] le one N) (iso : Γ ⊢[PRAAx] isometries U G N m y)
    (sub : Γ ⊢[PRAAx] inside U P A N m s y) :
    Γ ⊢[PRAAx] le s v := by
  have hg : Γ ⊢[PRAAx] lt zero N := hN
  have gram := translate_gram G _ A m s (isometry_at iso hg)
  have ok := RationalOrthogonalBasis.positivePivots_congr_matEq (matEq_symm gram) pos
  exact ambient_bound G P _ m s v sym piv pr tr
    (symmetric_positive_nonzero _ _ (metricGram_symmetric _ _ _ _ sym) ok) (inside_at sub hg)

theorem first_lower (a s d x : PTm n) (h : Γ ⊢[PRAAx] rationalLE (natCode s) x) :
    Γ ⊢[PRAAx] rationalLE (subtract (natCode (a*s)) (natCode d)) (multiply (natCode a) x) := by
  let Z := subtract (natCode (a*s)) (natCode d)
  have step := add_monotone _ _ _ _ (reflexive (Γ := Γ) Z) (natCode_order zero d (zero_le _))
  have sub : Γ ⊢[PRAAx] rationalLE Z (natCode (a*s)) :=
    rationalLE_of_rationalEq
      (rationalEq_trans (rationalEq_of_eq (add_zero_right _)) (rationalEq_recode _))
      (rationalEq_trans (rationalEq_of_eq (add_subtract_cancel _ _)) (rationalEq_recode _)) step
  exact transitive sub (rationalLE_congr (natCode_multiply a s) (.eqRefl _)
    (multiply_monotone _ _ _ (natCode_nonnegative a) h))

#print axioms translated_dimension
#print axioms first_lower

end LeanProofs.IPRA.Analysis.RationalIndependentColumns
