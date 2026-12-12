import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselFrame

/-! Compressing the weighted operator gives the weighted sum of
the individual amplitudes, with no orthogonality assumption. -/

set_option autoImplicit false
set_option maxHeartbeats 240000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel

open_ipra exports
open SpreadSingular (survivors subst_survivors)
open SpreadDualVolume (dimension matrices subst_dimension subst_matrices)
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalConjugation (point subst_point point_congr)
open GaussianRationalMatrixFiniteSums (scalarDot scalar_body_at subst_scalarData)
open GaussianRationalRightMapRank (rightMap subst_rightMap right_map_cell)
open GaussianRationalSyntheticDivision (qmul_congr)
open SpreadClassPairing (combination subst_combination entries combination_at)
open SpreadGramError (subst_inner)
open SpreadMatrixTrace (same subst_same read)
open SpreadOrthogonalProjector (adjoint subst_adjoint adjoint_at gram subst_gram)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem amplitude_cell (D : PTm 2) (g H M d y i j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i d) (hj : Γ ⊢[PRAAx] lt j d) :
    let u := frameData H M d y
    Γ ⊢[PRAAx] cell (inst2 (amplitude D) g u) i j ≐
      scalarDot (adjoint H M d) (inst2 (moved D) g u) M i j := by
  dsimp only
  ipra_rw [amplitude_at D g H M d y] using [subst_cell]
  exact right_map_cell _ _ _ _ _ _ _ hi hj

theorem amplitude_sum (X D : PTm 2) (H G M d x y : PTm n) :
    let B := combination X D G M x y
    Γ ⊢[PRAAx] same (rightMap (adjoint H M d) (rightMap B H M M d) d M d)
      (combination X (amplitude D) G d x (frameData H M d y)) d d := by
  dsimp only
  have h := applied (Γ := Γ) X D H G M d x y
  unfold same
  ipra_enter [hi] with [h] using [subst_rightMap,subst_combination,subst_adjoint,
    subst_frameData,subst_weighted]
  unfold SpreadMatrixTrace.row
  ipra_enter [hj] with [hi,h] using [subst_rightMap,subst_combination,subst_adjoint,
    subst_frameData,subst_weighted]
  refine (weighted_left _ _ _ _ _ _ _ _ _ _ _ _ h hi hj).eqSymm.eqTrans
    (Prf.eqTrans ?_ (combination_at _ _ _ _ _ _ _ _ hi hj).eqSymm)
  unfold SpreadGramError.inner
  ipra_qsum_congr [hg] with [hi,hj] using [subst_args,subst_adjoint,subst_frameData]
  refine Prf.eqTrans ?_ ((combo_at _ _ _ _ _ _ _).eqTrans
    (qmul_congr (.eqRefl _) (amplitude_cell D _ _ _ _ _ _ _ hi hj))).eqSymm
  unfold scalarDot
  ipra_qsum_congr [hk] using [subst_scalarData,subst_point,subst_args,subst_adjoint,subst_frameData]
  exact (sweep_at X (moved D) _ _ _ _ _ _ _).eqTrans
    (qmul_congr (.eqRefl _) (scalar_body_at _ _ _ _ _).eqSymm)

#print axioms amplitude_sum

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel
