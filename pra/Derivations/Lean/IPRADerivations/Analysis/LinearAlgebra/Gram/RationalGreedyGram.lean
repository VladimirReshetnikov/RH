import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalMetricCaps
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalProjectedCyclicCaps
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSchurEuclidean

/-! # Euclidean volume of columns selected from an isometric orbit

Every greedy column has squared length at most the original cap in
the orbit metric. Schur comparison then converts the volume to the
coordinate metric with a charge for the missing dimensions only. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.Analysis.RationalIndependentColumns

open_ipra
open GaussianRationalRowIndependence (transpose)
open RationalFullRankSolver (fullColumns gram_of_rank)
open RationalArgmin (rationalLE transitive)
open RationalArithmetic (multiply)
open RationalDivision (positive)
open RationalGreedySubspaceSelection (greedyRank greedyBasis greedy199Param subst_greedy199Param
  translateBlockBody inst2_translateBlockBody)
open RationalLocalInversion (scaleMat)
open RationalLoewnerAndFischer (rationalLE_mul_pos_left positive_power)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram matTrace)
open RationalOrthogonalBasis (completeBasis_rank_eq_m)
open RationalPositiveDefiniteEquivalence (loewnerLe)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalScalarPowerGaussianEmbedding (power)
open RationalSchurRatio (euclidean)
open RationalSpectralAndTraceBounds (posDef_trace_pos posDef_le_trace_id)
open RationalSymmetricFactorization (symmetric positivePivots)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {U : PTm 2} {G X m k N y a t : PTm n}

theorem isometric_caps (iso : Γ ⊢[PRAAx] isometries U G N m y)
    (cap : Γ ⊢[PRAAx] columnCap G X m k a) :
    Γ ⊢[PRAAx] imageCaps (translateBlockBody U) G (identityMat m) m N m k
      (greedy199Param G zero X m k y) a := by
  unfold imageCaps
  ipra_enter [hg] with [iso,cap] using [subst_isometries,subst_columnCap,subst_matMul,
    subst_identityMat,subst_inst2,subst_greedy199Param]
  ipra_rw [inst2_translateBlockBody] using [subst_columnCap,subst_matMul]
  exact cap_congr (matEq_symm (matMul_id_left _ _ _))
    (column_cap_mul (cap_metric_congr (matEq_symm (isometry_at iso hg)) cap))

theorem greedy_isometric (j : PTm n) (sg : Γ ⊢[PRAAx] symmetric G m)
    (pg : Γ ⊢[PRAAx] positivePivots G m) (hn : Γ ⊢[PRAAx] le one N)
    (iso : Γ ⊢[PRAAx] isometries U G N m y) (cap : Γ ⊢[PRAAx] columnCap G X m k a) :
    let d := greedy199Param G zero X m k y
    let B := greedyBasis (translateBlockBody U) G N m k d j
    let r := greedyRank (translateBlockBody U) G N m k d j
    Γ ⊢[PRAAx] positivePivots (metricGram G B m r) r ⋏ columnCap G B m r a := by
  have h := greedy_cap _ _ _ _ _ _ _ _ _ _ j sg pg hn (isometric_caps iso cap)
  exact .andI h.andE₁ (cap_congr (matMul_id_left _ _ _) h.andE₂)

theorem greedy_gram (j : PTm n) (sg : Γ ⊢[PRAAx] symmetric G m)
    (pg : Γ ⊢[PRAAx] positivePivots G m) (hn : Γ ⊢[PRAAx] le one N)
    (iso : Γ ⊢[PRAAx] isometries U G N m y) (cap : Γ ⊢[PRAAx] columnCap G X m k a)
    (ht : Γ ⊢[PRAAx] positive t) (h : Γ ⊢[PRAAx] loewnerLe G (scaleMat t (identityMat m) m m) m) :
    let d := greedy199Param G zero X m k y
    let B := greedyBasis (translateBlockBody U) G N m k d j
    let r := greedyRank (translateBlockBody U) G N m k d j
    Γ ⊢[PRAAx] rationalLE
      (multiply (determinant G m) (determinant (matMul (transpose B m r) B r m r) r))
      (multiply (power t (monus m r)) (power a r)) := by
  have e := greedy_isometric j sg pg hn iso cap
  exact transitive (euclidean sg pg e.andE₁ ht h)
    (rationalLE_mul_pos_left (positive_power t _ ht) (gram_of_cap sg e.andE₁ e.andE₂))

theorem greedy_trace (j : PTm n) (sg : Γ ⊢[PRAAx] symmetric G m)
    (pg : Γ ⊢[PRAAx] positivePivots G m) (hn : Γ ⊢[PRAAx] le one N)
    (iso : Γ ⊢[PRAAx] isometries U G N m y) (cap : Γ ⊢[PRAAx] columnCap G X m k a) :
    let d := greedy199Param G zero X m k y
    let B := greedyBasis (translateBlockBody U) G N m k d j
    let r := greedyRank (translateBlockBody U) G N m k d j
    (Γ ⊢[PRAAx] le one r) → (Γ ⊢[PRAAx] rationalLE
      (multiply (determinant G m) (determinant (matMul (transpose B m r) B r m r) r))
      (multiply (power (matTrace G m) (monus m r)) (power a r))) := by
  intro d B r hr
  have hv := (greedy_isometric j sg pg hn iso cap).andE₁
  have dim := (completeBasis_rank_eq_m G B m r sg pg hv).andE₂.andE₁
  have hm := le_trans hr (le_congr (.eqRefl _) dim.eqSymm (le_add_right _ _))
  exact greedy_gram j sg pg hn iso cap (posDef_trace_pos hm sg pg) (posDef_le_trace_id sg pg)

theorem euclidean_positive {V r : PTm n} (h : Γ ⊢[PRAAx] fullColumns V m r) :
    Γ ⊢[PRAAx] positive (determinant (matMul (transpose V m r) V r m r) r) := by
  have sym := RationalIdentityMetric.sym (Γ := Γ) m
  have piv := gram_of_rank _ _ _ _ sym (RationalIdentityMetric.pivots m) h
  have pos := RationalLoewnerAndFischer.positive_determinant_of_positivePivots _ _
    (RationalMatrixTraceAndProjectors.metricGram_symmetric _ _ _ _ sym) piv
  exact RationalOrthogonalBasis.positive_of_rationalEq pos
    (determinant_congr_matEq _ _ r (matMul_congr_left V r m r (matMul_id_right _ _ _)))

#print axioms euclidean_positive
#print axioms isometric_caps
#print axioms greedy_isometric
#print axioms greedy_gram
#print axioms greedy_trace

end LeanProofs.IPRA.Analysis.RationalIndependentColumns
