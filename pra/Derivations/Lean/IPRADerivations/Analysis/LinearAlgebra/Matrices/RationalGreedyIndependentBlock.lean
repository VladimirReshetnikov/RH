import IPRADerivations.Core.OrderTactics
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalGreedyBlockMoments

/-! # Greedy selection from an independent block

Normalize the source by its induced Gram matrix. The only moment
hypothesis left is an upper bound on the second moment of the
average of the translated range projectors. -/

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

def secondMoment (U : PTm 2) (G A N m s v b y : PTm n) :=
  let param := greedy199Param G (metricGram G A m s) A m s y
  let E := matAvg (translateEnergyBody U) N param m
  rationalLE (multiply (natCode (v * pw b (num 4))) (matTrace (matMul E E m m m) m))
    (natCode ((pw b (num 4) + num 9) * s * s))

theorem greedy_independent (U : PTm 2) (G P A N m s v b K logB logDen y : PTm n)
    (sym : Γ ⊢[PRAAx] symmetric G m) (piv : Γ ⊢[PRAAx] positivePivots G m)
    (pr : Γ ⊢[PRAAx] orthProjector G P m)
    (tr : Γ ⊢[PRAAx] RationalArgmin.rationalEq (matTrace P m) (natCode v))
    (pos : Γ ⊢[PRAAx] positivePivots (metricGram G A m s) s)
    (hN : Γ ⊢[PRAAx] le one N) (iso : Γ ⊢[PRAAx] isometries U G N m y)
    (sub : Γ ⊢[PRAAx] inside U P A N m s y)
    (hb : Γ ⊢[PRAAx] le (num 1000) b) (hs : Γ ⊢[PRAAx] le one s)
    (kpos : Γ ⊢[PRAAx] le one K) (kbound : Γ ⊢[PRAAx] le K (pw b two))
    (hd : Γ ⊢[PRAAx] le one logDen) (log : Γ ⊢[PRAAx] logEnough199 K logB logDen)
    (moment : Γ ⊢[PRAAx] secondMoment U G A N m s v b y) :
    let param := greedy199Param G (metricGram G A m s) A m s y
    let j := greedyStepCount199 v s logB logDen
    Γ ⊢[PRAAx] le (monus K one * v) (K * greedyRank (translateBlockBody U) G N m s param j) ⋏
      le (num 199 * j * s * logDen) (num 240 * v * logB) := by
  intro param j
  let H := metricGram G A m s
  have hH := metricGram_symmetric G A m s sym
  have nz := symmetric_positive_nonzero H s hH pos
  have size := translated_dimension U G P A N m s v y sym piv pr tr pos hN iso sub
  have rate : Γ ⊢[PRAAx] le (num 199 * s) (num 200 * v) := by
    exact Common.mul_le_mul (by ipra_le!) size
  exact greedy_199_200_subspace_selection U G H P A N m s v s b K logB logDen y
    sym piv hH pos pr tr hN iso sub (induced_error G A m s _ nz)
    hb (le_trans hs size) hs hs (le_refl s) (mul_le_mul_right s (Common.monus_le_self _ _))
    kpos kbound hd rate log moment (first_lower _ s _ _ (first_moment U G A N m s y nz hN iso))

#print axioms greedy_independent

end LeanProofs.IPRA.Analysis.RationalIndependentColumns
