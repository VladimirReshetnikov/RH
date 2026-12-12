import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselTileSlice

/-! The two amplitude tests may be given on entire classes of
columns. Check each rectangular slice by a right product with
a local adjoint, then recover all entries of the short sum. -/

set_option autoImplicit false
set_option maxHeartbeats 210000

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

def sliceLaw (P M : PTm 2) (H A C L z : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift C) ⟶
    same (slice (Syn.shift H) (Syn.shift C) (Syn.shift L) (var 0))
      (shiftedSlice P M (Syn.shift A) (Syn.shift C) (Syn.shift L) (Syn.shift z) (var 0))
      (Syn.shift C * Syn.shift L) (Syn.shift L))

ipra_subst sliceLaw [Syn.subst_shift,Syn.shift_subst]

theorem slice_column (P M : PTm 2) (H A C L z i j : PTm n)
    (h : Γ ⊢[PRAAx] sliceLaw P M H A C L z)
    (hi : Γ ⊢[PRAAx] lt i (C*L)) (hj : Γ ⊢[PRAAx] lt j (C*L)) :
    Γ ⊢[PRAAx] cell H i j ≐ cell (shiftedSlice P M A C L z (quo j L)) i (rem j L) := by
  have ha := column_class hj
  ipra_specialize h at (quo j L) as e with [ha] using [sliceLaw,subst_same,subst_slice,subst_shiftedSlice]
  have qr := div_mod_at (x := j) (Common.pos_of_one_le
    (OrderTactics.one_le_of_mul_right (le_trans (Common.one_le_succ _) hj)))
  have packed := qr.andE₁.eqTrans (congrAdd (mul_comm _ _) (.eqRefl _))
  exact (cell_congr (.eqRefl _) (.eqRefl _) packed).eqTrans
    ((slice_at _ _ _ _ _ _ hi qr.andE₂).eqSymm.eqTrans (read e hi qr.andE₂))

theorem tile_test (P Q M : PTm 2) (H A C L u i : PTm n)
    (l : Γ ⊢[PRAAx] classWidth u ≐ L)
    (p : Γ ⊢[PRAAx] contract P Q C (pairT i u))
    (h : Γ ⊢[PRAAx] sliceLaw P M H A C L (pairT i u)) :
    Γ ⊢[PRAAx] columnTest (route P) H A
      (adjoint (tiles P M C L (pairT i u)) (C*L) (C*L)) C L (pairT i u) := by
  unfold columnTest columnRow
  ipra_enter [ht,hj] with [l,p,h] using [subst_cell,subst_tiles,subst_adjoint,subst_stripDot,
    subst_sliceLaw,subst_classWidth,subst_contract]
  ipra_rw [route_at P _ _ _ _ l] using [subst_stripDot]
  have ha := range_at _ _ _ _ p.andE₁ (column_class hj)
  exact (slice_column _ _ _ _ _ _ _ _ _ h ht hj).eqTrans
    (tile_short _ _ _ _ _ _ _ _ _ ha ht hj (.eqRefl _)).eqSymm

#print axioms slice_column
#print axioms tile_test

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel
