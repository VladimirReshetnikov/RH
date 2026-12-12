import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselKeptProjection

/-! Pass a common scale through an arbitrary product. This identifies the discarded columns of the retained projector with the exact table charged by the split-prime estimate. -/

set_option autoImplicit false
set_option maxHeartbeats 350000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel

open_ipra exports
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalRightMapRank (rightMap subst_rightMap right_map_cell)
open GaussianRationalSyntheticDivision (qone subst_qone qmul_congr)
open GaussianRationalHorner (qmul qadd canonical subst_qmul)
open GaussianRationalMetric (qsub subst_qsub)
open SpreadProjectionPairing (orthogonal)
open SpreadMatrixTrace (same subst_same read chain pre post flip)
open SpreadOrthogonalProjector (adjoint subst_adjoint adjoint_at gram subst_gram product_canonical)
open SpreadGramError (removed subst_removed residual_at unit_cells unit_star unit_right unit_at)
open GaussianRationalMatrixFiniteSums (scalarDot scalar_body_at subst_scalarData)
open GaussianRationalFiniteSum (sum_multiply)
open GaussianRationalNaturalScale (subst_naturalPoint)
open SpreadRamifiedBudget (accuracy)
open SpreadClassPairing (combination)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem stretch_product (L H X M d a : PTm n)
    (hx : Γ ⊢[PRAAx] same X (stretch H M d a) M d) :
    Γ ⊢[PRAAx] same (rightMap L X M M d) (stretch (rightMap L H M M d) M d a) M d := by
  unfold same SpreadMatrixTrace.row
  ipra_enter [hi,hj] with [hx] using [subst_stretch,subst_same,subst_cell,subst_rightMap]
  refine (right_map_cell _ _ _ _ _ _ _ hi hj).eqTrans (Prf.eqTrans ?_
    ((stretch_at _ _ _ _ _ _ hi hj).eqTrans
      (qmul_congr (.eqRefl _) (right_map_cell _ _ _ _ _ _ _ hi hj))).eqSymm)
  unfold scalarDot
  refine Prf.eqTrans ?_ (sum_multiply _ _ _ _)
  ipra_qsum_congr [hk] with [hx,hj] using [subst_stretch,subst_same,subst_scalarData,subst_naturalPoint]
  have e := (read hx hk hj).eqTrans (stretch_at _ _ _ _ _ _ hk hj)
  refine (scalar_body_at _ _ _ _ _).eqTrans ((qmul_congr (.eqRefl _) e).eqTrans (Prf.eqTrans ?_
    (qmul_congr (.eqRefl _) (scalar_body_at _ _ _ _ _)).eqSymm))
  ipra_gauss_eq

theorem removed_columns (D : PTm 2) (H Y G P M d b y : PTm n)
    (hx : Γ ⊢[PRAAx] same Y (stretch H M d (accuracy b)) M d) :
    let L := combination firstRow D G M P y
    Γ ⊢[PRAAx] same (removed (keep L M) Y M d) (columns D H G P M d b y) M d :=
  chain (removed_keep _ _ _ _) (stretch_product _ _ _ _ _ _ hx)

#print axioms stretch_product
#print axioms removed_columns

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel
