import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselKeptStable

/-! If each matrix of a representation commutes with an operator,
so does the weighted combination for any coefficient program. -/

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
open GaussianRationalConjugation (subst_point)
open SpreadClassPairing (combination combination_at subst_combination)
open SpreadGramError (subst_inner)
open SpreadInducedAction (commutes subst_commutes stable subst_stable)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem weighted_combination (X D : PTm 2) (G M x y : PTm n) :
    Γ ⊢[PRAAx] weighted X D (combination X D G M x y) G M M x y := by
  unfold weighted weighted_row
  ipra_enter [hi,hj] using [subst_combination,subst_cell,subst_inner]
  exact combination_at _ _ _ _ _ _ _ _ hi hj

private theorem swap (D : PTm 2) (U G M y i j g : PTm n)
    (h : Γ ⊢[PRAAx] stable D U G M y)
    (hi : Γ ⊢[PRAAx] lt i M) (hj : Γ ⊢[PRAAx] lt j M) (hg : Γ ⊢[PRAAx] lt g G) :
    Γ ⊢[PRAAx] scalarDot U (inst2 D g y) M i j ≐ cell (inst2 (moved D) g (frameData U M M y)) i j := by
  have e : Γ ⊢[PRAAx] commutes (inst2 D g y) U M := by
    ipra_elim h at g with [hg] using [stable,subst_commutes]
  exact (right_map_cell _ _ _ _ _ _ _ hi hj).eqSymm.eqTrans
    ((read e hi hj).eqSymm.eqTrans ((right_map_cell _ _ _ _ _ _ _ hi hj).eqTrans
      (moved_cell D _ _ _ _ _ _ _ hi hj).eqSymm))

theorem combination_commutes (X D : PTm 2) (U G M x y : PTm n)
    (h : Γ ⊢[PRAAx] stable D U G M y) :
    Γ ⊢[PRAAx] commutes U (combination X D G M x y) M := by
  have l := weighted_combination (Γ := Γ) X D G M x y
  have r := applied (Γ := Γ) X D U G M M x y
  unfold commutes same SpreadMatrixTrace.row
  ipra_enter [hi,hj] with [h,l,r] using [subst_combination,subst_rightMap,subst_cell,
    subst_weighted,subst_frameData,subst_stable]
  refine (weighted_left _ _ _ _ _ _ _ _ _ _ _ _ l hi hj).eqSymm.eqTrans
    (Prf.eqTrans ?_ (weighted_at r hi hj).eqSymm)
  unfold SpreadGramError.inner
  ipra_qsum_congr [hg] with [h,hi,hj] using [subst_args,subst_frameData,subst_stable]
  refine Prf.eqTrans ?_ ((combo_at _ _ _ _ _ _ _).eqTrans
    (qmul_congr (.eqRefl _) (swap _ _ _ _ _ _ _ _ h hi hj hg).eqSymm)).eqSymm
  unfold scalarDot
  ipra_qsum_congr [hk] using [subst_scalarData,subst_args,subst_point]
  exact (sweep_at X D _ _ _ _ _ _ _).eqTrans
    (qmul_congr (.eqRefl _) (scalar_body_at _ _ _ _ _).eqSymm)

#print axioms weighted_combination
#print axioms combination_commutes

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel
