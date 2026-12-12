import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselApply

/-! The combination of the translates of a frame equals
the combined operator applied to that frame. -/

set_option autoImplicit false
set_option maxHeartbeats 235000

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

theorem moved_cell (D : PTm 2) (g H M d y i j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i M) (hj : Γ ⊢[PRAAx] lt j d) :
    Γ ⊢[PRAAx] cell (inst2 (moved D) g (frameData H M d y)) i j ≐
      scalarDot (inst2 D g y) H M i j := by
  ipra_rw [moved_at D g H M d y] using [subst_cell]
  exact right_map_cell _ _ _ _ _ _ _ hi hj

theorem applied (X D : PTm 2) (H G M d x y : PTm n) :
    Γ ⊢[PRAAx] weighted X (moved D) (rightMap (combination X D G M x y) H M M d)
      G M d x (frameData H M d y) := by
  unfold weighted
  ipra_enter [hi] using [subst_weighted_row,subst_rightMap,subst_combination,subst_frameData]
  unfold weighted_row
  ipra_enter [hj] with [hi] using [subst_inner,subst_rightMap,subst_combination,subst_frameData]
  refine (apply_at X D _ _ _ _ _ _ _ _ hi hj).eqTrans ?_
  unfold SpreadGramError.inner
  ipra_qsum_congr [hg] with [hi,hj] using [subst_args,subst_frameData]
  refine Prf.eqTrans ?_ ((combo_at _ _ _ _ _ _ _).eqTrans
    (qmul_congr (.eqRefl _) (moved_cell D _ _ _ _ _ _ _ hi hj))).eqSymm
  unfold scalarDot
  ipra_qsum_congr [hk] using [subst_scalarData,subst_point,subst_args]
  exact (right_kernel_at X D _ _ _ _ _ _ _).eqTrans
    (qmul_congr (.eqRefl _) (scalar_body_at _ _ _ _ _).eqSymm)

#print axioms applied

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel
