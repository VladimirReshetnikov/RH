import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselRemainderMoment

/-! One family of right products suffices. Read the base
residual from the first block and take the adjoint at both
addresses to get the translated row. -/

set_option autoImplicit false
set_option maxHeartbeats 275000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel

open_ipra exports
open SpreadSingular (survivors subst_survivors)
open SpreadDualVolume (dimension matrices subst_dimension subst_matrices)
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalRightMapRank (rightMap right_map_cell subst_rightMap)
open GaussianRationalFiberVandermonde (table_lookup subst_table)
open SpreadGramError (centered subst_centered centered_at quotient unitFraction sub_congr)
open SpreadMatrixTrace (same subst_same read chain flip pre post)
open SpreadPairingFlat (slot subst_slot)
open SpreadRepeatedEnergy (flattened subst_flattened)
open SpreadTranslatedUnitary (isometry subst_isometry)
open SpreadRestriction (inclusion subst_inclusion)
open GaussianRationalPermutationSum (range_at)
open GaussianRationalPermutationSum (contract subst_contract)
open SpreadOrthogonalProjector (adjoint subst_adjoint)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem remainder_row (f inv loc E : PTm 2) (B G d u x h V i : PTm n)
    (hd : Γ ⊢[PRAAx] le one d) (hi : Γ ⊢[PRAAx] lt (inst2 loc i u) B)
    (r : Γ ⊢[PRAAx] rowAction f inv G B x u)
    (c : Γ ⊢[PRAAx] rightRows f loc E E V G d u h h i) :
    Γ ⊢[PRAAx] orbitRow f loc (stars E) (packedRows (stars E) B d (pairT d h))
      V G d u (pairT d h) i := by
  unfold orbitRow
  ipra_enter [hg] with [hd,hi,r,c] using [subst_rowAction,subst_rightRows,subst_packedRows,
    subst_flattened,subst_rightMap]
  have hj := range_at _ _ _ _ (row_action_at r hg).andE₁.andE₁ hi
  refine match_flat hd (packed_row _ _ _ _ _ hj) ?_
  ipra_scope g sh Δ shifting [d,h]
  ipra_rw [stars_at E g d' h'] using [subst_rightMap,subst_same]
  exact reverse_cell E _ _ _ _ _ (right_rows_at c hg)

def remainderAction (f loc E P Q M : PTm 2) (J G C L u h : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift J) ⟶
    let z := pairT (var 0) (Syn.shift u)
    contract P Q (Syn.shift C) z ⋏ localUnits M (Syn.shift C) (Syn.shift L) z ⋏
    sliceRows f loc E E P M (Syn.shift G) (Syn.shift C) (Syn.shift L) (Syn.shift u)
      (Syn.shift h) (Syn.shift h) (var 0))

ipra_subst remainderAction [Syn.subst_shift,Syn.shift_subst]

theorem remainder_orbits {f inv loc back E P Q M : PTm 2} {J G B C L u x h : PTm n}
    (hd : Γ ⊢[PRAAx] le one (C*L)) (c : Γ ⊢[PRAAx] classCount u ≐ C)
    (l : Γ ⊢[PRAAx] classWidth u ≐ L) (inc : Γ ⊢[PRAAx] inclusion loc back J B u)
    (r : Γ ⊢[PRAAx] rowAction f inv G B x u)
    (e : Γ ⊢[PRAAx] remainderAction f loc E P Q M J G C L u h) :
    let d := C*L
    Γ ⊢[PRAAx] orbitValues f loc (translates P M) (stars E) (packedRows (stars E) B d (pairT d h))
      J G d u (pairT d h) := by
  dsimp only [orbitValues]
  ipra_enter [hi] with [hd,c,l,inc,r,e] using [subst_inclusion,subst_rowAction,subst_packedRows,
    subst_isometry,subst_orbitRow,subst_classCount,subst_classWidth,subst_remainderAction]
  ipra_specialize e at (var 0) as t with [hi] using [remainderAction,subst_contract,subst_localUnits,subst_sliceRows]
  ipra_rcases t as ⟨p,b,v⟩
  ipra_rw [translates_at P M (var 0) _ _ _ c l] using [subst_isometry,subst_orbitRow]
  have hj := (SpreadRestriction.image _ _ _ _ _ _ inc hi).andE₁
  have a := forward_columns P Q M _ _ _ _ l p
  have y := class_rows _ _ _ _ _ _ _ _ _ _ _ _ _ a (tile_rows l p v)
  exact .andI (class_isometry (inverse_columns _ _ _ _ _ _ _ l p b))
    (remainder_row _ _ _ _ _ _ _ _ _ _ _ _ hd hj r y)

#print axioms remainder_row
#print axioms remainder_orbits

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel
