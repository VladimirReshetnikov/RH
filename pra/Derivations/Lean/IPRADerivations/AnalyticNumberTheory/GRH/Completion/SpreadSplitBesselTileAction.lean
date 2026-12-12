import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselTileLaw

/-! Assemble both action laws from the same class permutation
and local matrices. Only the two rectangular slice laws refer
to the original amplitude families. -/

set_option autoImplicit false
set_option maxHeartbeats 260000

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

def sliceRows (f loc H A P M : PTm 2) (G C L u h a i : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift G) ⟶
    let r := inst2 f (inst2 loc (Syn.shift i) (Syn.shift u)) (pairT (var 0) (Syn.shift u))
    sliceLaw P M (inst2 H r (Syn.shift h)) (inst2 A (var 0) (Syn.shift a))
      (Syn.shift C) (Syn.shift L) (pairT (Syn.shift i) (Syn.shift u)))

def tileAction (f loc H W A U P Q M : PTm 2) (J G C L u h w a z : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift J) ⟶
    let x := pairT (var 0) (Syn.shift u)
    contract P Q (Syn.shift C) x ⋏ localUnits M (Syn.shift C) (Syn.shift L) x ⋏
    sliceRows f loc H A P M (Syn.shift G) (Syn.shift C) (Syn.shift L) (Syn.shift u)
      (Syn.shift h) (Syn.shift a) (var 0) ⋏
    sliceRows f loc W U P M (Syn.shift G) (Syn.shift C) (Syn.shift L) (Syn.shift u)
      (Syn.shift w) (Syn.shift z) (var 0))

ipra_subst sliceRows [Syn.subst_shift,Syn.shift_subst]
ipra_subst tileAction [Syn.subst_shift,Syn.shift_subst]

theorem tile_rows {f loc H A P Q M : PTm 2} {G C L u h a i : PTm n}
    (l : Γ ⊢[PRAAx] classWidth u ≐ L)
    (p : Γ ⊢[PRAAx] contract P Q C (pairT i u))
    (v : Γ ⊢[PRAAx] sliceRows f loc H A P M G C L u h a i) :
    Γ ⊢[PRAAx] classRows f loc H A (route P) (tiles P M C L (pairT i u)) G C L u h a i := by
  unfold classRows
  ipra_enter [hg] with [l,p,v] using [subst_contract,subst_classWidth,subst_sliceRows,subst_columnTest,
    subst_tiles,subst_adjoint]
  ipra_specialize v at (var 0) as t with [hg] using [sliceRows,subst_sliceLaw]
  exact tile_test _ _ _ _ _ _ _ _ _ l p t

theorem tile_action {f loc H W A U P Q M : PTm 2} {J G C L u h w a z : PTm n}
    (c : Γ ⊢[PRAAx] classCount u ≐ C) (l : Γ ⊢[PRAAx] classWidth u ≐ L)
    (e : Γ ⊢[PRAAx] tileAction f loc H W A U P Q M J G C L u h w a z) :
    Γ ⊢[PRAAx] classAction f loc (translates P M) H W A U (route P) (route Q) J G C L u h w a z := by
  unfold classAction
  ipra_enter [hi] with [c,l,e] using [subst_classCount,subst_classWidth,subst_tileAction,
    subst_classUnit,subst_classColumns,subst_adjoint,subst_classRows]
  ipra_specialize e at (var 0) as t with [hi] using [tileAction,subst_contract,subst_localUnits,subst_sliceRows]
  ipra_rcases t as ⟨p,b,x,y⟩
  ipra_rw [translates_at P M (var 0) _ _ _ c l] using [subst_classUnit,subst_classColumns,
    subst_adjoint,subst_classRows]
  exact .andI (inverse_columns _ _ _ _ _ _ _ l p b) (.andI (forward_columns _ _ _ _ _ _ _ l p)
    (.andI (tile_rows l p x) (tile_rows l p y)))

#print axioms tile_rows
#print axioms tile_action

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel
