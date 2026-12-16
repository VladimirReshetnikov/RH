import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalAbsorbedRank

/-! # Transfer a greedy gain estimate to a spanning pool

The witness C is only used to compare spans. The selector inspects
the original columns of Y and does not use any entries of C. -/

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

open RationalOrthogonalBasis (absorbBasis absorbRank absorbGain absorbCols_kernel_complement subMat_full)
open RationalGreedySubspaceSelection (greedyBasis greedyRank greedyPick greedy199Param
  translateBlockBody inst2_translateBlockBody greedyPick_maximal_gain greedyPick_in_range
  greedyRank_succ greedyBlocks_invariant greedyBlocks_rankSequence greedyRankBody greedyParam
  inst2_greedyRankBody)
open RationalMetricTraceInequalities (orthProjector)
open RationalDivision (rationalEq_of_eq)
open private inPamb_translateBlock from
  IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalGreedySubspaceSelection

theorem translated_factor (U : PTm 2) (G H J g y : PTm n) {X Y C m s k : PTm n}
    (factor : Γ ⊢[PRAAx] matEq (matMul Y C m k s) X m s) :
    let x := greedy199Param G H X m s y
    let z := greedy199Param G J Y m k y
    let W := translateBlockBody U
    Γ ⊢[PRAAx] matEq (matMul (inst2 W g z) C m k s) (inst2 W g x) m s := by
  intro x z W
  let V := inst2 U g y
  refine matEq_trans (matMul_congr_left C m k s (matEq_of_eq (inst2_translateBlockBody U g G J Y m k y))) ?_
  refine matEq_trans (matMul_assoc V Y C m m k s) ?_
  exact matEq_trans (matMul_congr_right V m m s factor)
    (matEq_of_eq (inst2_translateBlockBody U g G H X m s y).eqSymm)

theorem greedy_gain_le (U : PTm 2) (H J y : PTm n) {G V X Y C m r s k N : PTm n}
    (sym : Γ ⊢[PRAAx] symmetric G m) (piv : Γ ⊢[PRAAx] positivePivots G m)
    (pos : Γ ⊢[PRAAx] positivePivots (metricGram G V m r) r)
    (hN : Γ ⊢[PRAAx] le one N) (factor : Γ ⊢[PRAAx] matEq (matMul Y C m k s) X m s) :
    let x := greedy199Param G H X m s y
    let z := greedy199Param G J Y m k y
    let W := translateBlockBody U
    Γ ⊢[PRAAx] le (absorbGain G V (inst2 W (greedyPick W G V r N m s x) x) m r s)
      (absorbGain G V (inst2 W (greedyPick W G V r N m k z) z) m r k) := by
  intro x z W
  let g := greedyPick W G V r N m s x
  have hg : Γ ⊢[PRAAx] lt g N := greedyPick_in_range W hN
  exact le_trans (gain_le G V _ _ C m r s k sym piv pos (translated_factor U G H J g y factor))
    (greedyPick_maximal_gain W hg)

theorem rank_gap {K v r : PTm n} (hk : Γ ⊢[PRAAx] le one K)
    (hr : Γ ⊢[PRAAx] le r v) (gap : Γ ⊢[PRAAx] lt (K*r) (monus K one*v)) :
    Γ ⊢[PRAAx] le v (K * monus v r) := by
  have eq : Γ ⊢[PRAAx] monus K one*v + v ≐ (one + monus K one)*v := by ipra_ring
  have e := (congrMul (eq_add_of_le hk).eqSymm (.eqRefl v)).eqTrans
    (congrMul (.eqRefl K) (eq_add_of_le hr))
  exact RationalPrimeValuationOrder.le_of_add_le_add_left
    (le_congr (.eqRefl _) ((eq.eqTrans e).eqTrans (mul_add _ _ _)) (add_le_add_right v (le_of_lt gap)))

theorem gain_recurrence {v a r t d : PTm n}
    (hr : Γ ⊢[PRAAx] le r v) (step : Γ ⊢[PRAAx] t ≐ r+d)
    (gain : Γ ⊢[PRAAx] le (num 199 * monus v r * a) (num 200 * v * d)) :
    Γ ⊢[PRAAx] le (num 200*v*r + num 199*a*v) (num 200*v*t + num 199*a*r) := by
  let L := num 200*v*r + num 199*a*r
  have left := congrAdd (Γ := Γ) (.eqRefl (num 200*v*r)) (congrMul (.eqRefl (num 199*a)) (eq_add_of_le hr))
  have right := congrAdd (congrMul (.eqRefl (num 200*v)) step) (.eqRefl (num 199*a*r))
  exact le_congr (left.eqTrans (show Γ ⊢[PRAAx] _ ≐ L + num 199 * monus v r * a by unfold L; ipra_ring)).eqSymm
    (right.eqTrans (show Γ ⊢[PRAAx] _ ≐ L + num 200*v*d by unfold L; ipra_ring)).eqSymm (add_le_add_left L gain)

#print axioms greedy_gain_le

end LeanProofs.IPRA.Analysis.RationalIndependentColumns
