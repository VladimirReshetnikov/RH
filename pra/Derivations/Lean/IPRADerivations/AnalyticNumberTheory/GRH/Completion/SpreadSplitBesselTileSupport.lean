import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselTile

/-! A column of the assembled matrix reads the inverse class.
A column of its adjoint reads the forward class. The latter
support law does not require any inverse data. -/

set_option autoImplicit false
set_option maxHeartbeats 225000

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

theorem tile_support (P Q M : PTm 2) (C L z j : PTm n)
    (h : Γ ⊢[PRAAx] contract P Q C z) (hj : Γ ⊢[PRAAx] lt j (C*L)) :
    Γ ⊢[PRAAx] supported (tiles P M C L z) C L j (inst2 Q (quo j L) z) := by
  unfold supported supportedAt
  ipra_enter [ha,ht,ne] with [h,hj] using [subst_contract,subst_tiles,subst_cell,subst_qzero]
  have inv := inverse_at _ _ _ _ _ h.andE₂.andE₂.andE₁ ha
  refine (tile_row _ _ _ _ _ _ _ _ ha ht hj).eqTrans (sel_zero (eqb_of_ne (.impI ?_)))
  exact ne.wk.impE ((congrInst2 Q Prf.hyp0.eqSymm (.eqRefl _)).eqTrans inv.wk)

theorem adjoint_support (P M : PTm 2) (C L z j : PTm n)
    (hj : Γ ⊢[PRAAx] lt j (C*L)) :
    Γ ⊢[PRAAx] supported (adjoint (tiles P M C L z) (C*L) (C*L)) C L j
      (inst2 P (quo j L) z) := by
  unfold supported supportedAt
  ipra_enter [ha,ht,ne] with [hj] using [subst_tiles,subst_adjoint,subst_cell,subst_qzero]
  ipra_scope [a,t] sh Δ
  have hi := Order.mul_add_lt_mul ha ht
  have qr := BlockSum.qr_block (i := a) (Common.pos_of_one_le (le_trans (Common.one_le_succ _) ht)) ht
  refine (adjoint_at _ _ _ _ _ hj hi).eqTrans (Prf.eqTrans (point_congr ?_) point_zero)
  refine (tile_value _ _ _ _ _ _ _ hj hi).eqTrans (sel_zero (eqb_of_ne (.impI ?_)))
  exact ne.wk.impE (Prf.hyp0.eqTrans qr.andE₁.wk)

#print axioms tile_support
#print axioms adjoint_support

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel
