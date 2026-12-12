import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceProductTerms

/-! Columns of the interchange array are the weighted
coordinate products of the original matrices. The weight is
constant during the matrix contraction. -/

set_option autoImplicit false
set_option maxHeartbeats 250000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborObservation

open_ipra
open LeanProofs.IPRA.Analysis

open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalPowerAlgebra (qmul_commutative commute_nested)
open GaussianReciprocalHorner (qmul_associative)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalFiniteSum (sum subst_sum termsEqual multiply_body_at sum_multiply)
open GaussianRationalFubini (row column row_entry column_entry row_sum_at column_sum_at)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalMatrixFiniteSums (scalarBody scalarData subst_scalarData scalar_body_at)
open GaussianRationalRightMapRank (rightMap subst_rightMap right_map_cell)
open SpreadNeighborSquareShell (trace subst_trace value subst_value)
variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem column_at (left : Bool) (T W : PTm 2) (ℓ i j X d z : PTm n)
    (hi : Γ ⊢[PRAAx] lt i d) (hj : Γ ⊢[PRAAx] lt j d) :
    Γ ⊢[PRAAx] column (panel left T W) ℓ d (pos i j (grid X d z)) ≐
      inst2 (body (moved left T) (lifted W)) ℓ (pos i j (grid X d z)) := by
  refine Prf.eqTrans ?_ (body_at _ _ _ _ _ _).eqSymm
  refine Prf.eqTrans ?_ (qmul_congr ((lifted_at W ℓ X d z).eqSymm)
    (show Γ ⊢[PRAAx] cell (act left (inst2 T ℓ z) X d) i j ≐ _ from ?_))
  · refine Prf.eqTrans ?_ (qmul_congr (.eqRefl _) (evaluate _ _ _ _ _ _ hi hj).eqSymm)
    refine Prf.eqTrans ?_ (sum_multiply scalarBody _ _ _)
    unfold column
    apply GaussianRationalFiniteSum.sum_congr_bounded
    unfold termsEqual
    ipra_enter [_hk] using [subst_pos,subst_grid,subst_arg]
    rw [← GaussianRationalFubini.column_body_at]
    exact (column_entry _ _ _ _).eqTrans ((panel_at _ _ _ _ _ _ _ _ _ _).eqTrans
      (multiply_body_at _ _ _ _).eqSymm)
  · ipra_rw [moved_at left T ℓ X d z (Γ := Γ)] using [subst_cell]

theorem columns (left : Bool) (T W : PTm 2) (i j X d f z : PTm n)
    (hi : Γ ⊢[PRAAx] lt i d) (hj : Γ ⊢[PRAAx] lt j d) :
    Γ ⊢[PRAAx] GaussianRationalFubini.columnFirst (panel left T W) d f (pos i j (grid X d z)) ≐
      combination (moved left T) (lifted W) f (grid X d z) i j := by
  unfold GaussianRationalFubini.columnFirst combination
  apply GaussianRationalFiniteSum.sum_congr_bounded
  unfold termsEqual
  ipra_enter [_hl] with [hi,hj] using [subst_pos,subst_grid]
  rw [← GaussianRationalFubini.column_sum_body_at]
  exact (column_sum_at _ _ _ _).eqTrans (column_at _ _ _ _ _ _ _ _ _ hi hj)

#print axioms columns

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborObservation
