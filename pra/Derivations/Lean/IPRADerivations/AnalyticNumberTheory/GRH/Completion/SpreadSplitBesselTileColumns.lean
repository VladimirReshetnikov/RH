import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselTileRoute

/-! The routed columns meet all support and orthonormality
tests for a translate. The only matrix hypothesis is on the
small isometry at each class. -/

set_option autoImplicit false
set_option maxHeartbeats 250000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel

open_ipra exports
open SpreadSingular (survivors subst_survivors)
open SpreadDualVolume (dimension matrices subst_dimension subst_matrices)
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalRightMapRank (rightMap right_map_cell subst_rightMap)
open GaussianRationalRightInverseRank (identityCells subst_identityCells)
open SpreadSingular (field subst_field nonempty)
open SpreadMatrixTrace (same subst_same read chain flip pre post assoc star reverse_product)
open SpreadOrthogonalProjector (adjoint subst_adjoint adjoint_at)
open SpreadTranslatedUnitary (isometry subst_isometry)
open SpreadInducedAction (identity_of_same same_self)
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel sel_zero sel_one)
open GaussianRationalFiberVandermonde (table_lookup subst_table)
open GaussianScalarColumnSelection (cell_congr)
open GaussianRationalHorner (qzero subst_qzero)
open GaussianRationalConjugation (point_zero point_congr)
open GaussianRationalPermutationSum (contract subst_contract range_at inverse_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem column_class {C L j : PTm n} (hj : Γ ⊢[PRAAx] lt j (C*L)) :
    Γ ⊢[PRAAx] lt (quo j L) C :=
  Division.quo_lt_of_lt_mul (Common.pos_of_one_le
    (OrderTactics.one_le_of_mul_right (le_trans (Common.one_le_succ _) hj)))
    (lt_congr (.eqRefl _) (mul_comm _ _) hj)

theorem forward_columns (P Q M : PTm 2) (C L u i : PTm n)
    (l : Γ ⊢[PRAAx] classWidth u ≐ L)
    (p : Γ ⊢[PRAAx] contract P Q C (pairT i u)) :
    let z := pairT i u
    Γ ⊢[PRAAx] classColumns (route P) (adjoint (tiles P M C L z) (C*L) (C*L)) C L z := by
  dsimp only [classColumns]
  ipra_enter [hj] with [l,p] using [subst_supported,subst_tiles,subst_contract,subst_classWidth,subst_adjoint]
  ipra_rw [route_at P _ _ _ _ l] using [subst_supported]
  exact .andI (range_at _ _ _ _ p.andE₁ (column_class hj)) (adjoint_support _ _ _ _ _ _ hj)

theorem inverse_columns (P Q M : PTm 2) (C L u i : PTm n)
    (l : Γ ⊢[PRAAx] classWidth u ≐ L)
    (p : Γ ⊢[PRAAx] contract P Q C (pairT i u))
    (h : Γ ⊢[PRAAx] localUnits M C L (pairT i u)) :
    let z := pairT i u
    Γ ⊢[PRAAx] classUnit (route Q) (tiles P M C L z) C L z := by
  refine .andI ?_ ?_
  · unfold classColumns
    ipra_enter [hj] with [l,p] using [subst_supported,subst_tiles,subst_contract,subst_classWidth]
    ipra_rw [route_at Q _ _ _ _ l] using [subst_supported]
    exact .andI (range_at _ _ _ _ p.andE₂.andE₁ (column_class hj)) (tile_support _ _ _ _ _ _ _ p hj)
  · unfold columnTest columnRow
    ipra_enter [ht,hj] with [h,l,p] using [subst_localUnits,subst_contract,subst_classWidth,
      subst_unitTable,subst_cell,subst_stripDot,subst_tiles,subst_adjoint]
    ipra_rw [route_at Q _ _ _ _ l] using [subst_stripDot]
    have hc := column_class hj
    exact tile_identity _ _ _ _ _ _ _ _ h (range_at _ _ _ _ p.andE₂.andE₁ hc) ht hj
      (inverse_at _ _ _ _ _ p.andE₂.andE₂.andE₂ hc)

#print axioms forward_columns
#print axioms inverse_columns

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel
