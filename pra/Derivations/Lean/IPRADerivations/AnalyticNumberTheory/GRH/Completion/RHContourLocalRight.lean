import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourListsAppend
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourListsMarks

/-! For the marked contour, only roots with crossing bit one need
to avoid the right side. This condition passes through concatenations
and through the finite fold of character blocks. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourLocalRight

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length append subst_append
  append_length append_left append_right_at offset_lt fold subst_fold fold_zero fold_succ
  block empty_length)
open GaussianRationalL1 (rawDen subst_rawDen)
open RetainedInteriorRootSquare (realPositive realNegative)
open RetainedRectangleRootSelection (crossingBit subst_crossingBit)
open ContourCountRoots (offSides)
open ContourJoinNonvanishing (subst_offSides)
open RHContourListsAppend (off_sides_at row_append)
open RHContourListsMarks (fine markS markL markU)
open SideMarksLines (leftSide heightSide subst_leftSide subst_heightSide marked_entry_off_sides
  subst_realPositive subst_realNegative)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

def rightRow (J S X U r : PTm n) : Fm PTm n :=
  (crossingBit J S X U r ≐ one) ⟶ neg (realPositive J r ≐ two*rawDen r+realNegative r)

ipra_subst rightRow [neg,two,one]

def clear (J S X U R : PTm n) : Fm PTm n :=
  .all (lt (var 0) (length (Syn.shift R)) ⟶
    rightRow (Syn.shift J) (Syn.shift S) (Syn.shift X) (Syn.shift U) (entry (Syn.shift R) (var 0)))

ipra_subst clear [Syn.shift_subst,Syn.subst_shift]

theorem clear_at (J S X U R i : PTm n) (h : Γ ⊢[PRAAx] clear J S X U R) :
    Γ ⊢[PRAAx] lt i (length R) ⟶ rightRow J S X U (entry R i) := by
  ipra_elim h at i using [clear]

theorem of_off_sides (J S X U R : PTm n) (h : Γ ⊢[PRAAx] offSides J S X U R) :
    Γ ⊢[PRAAx] clear J S X U R := by
  ipra_enter [hi] with [h] using [subst_offSides]
  ipra_rcases (off_sides_at _ _ _ _ _ (var 0) h).impE hi as miss | strict
  · exact .impI (.botE _ (Foundations.BoundedReflection.one_ne_zero _
      (Prf.hyp0.eqSymm.eqTrans miss.wk)))
  · exact .impI (.impI (le_lt_absurd _ (le_congr Prf.hyp0 (.eqRefl _) (le_refl _))
      strict.andE₂.andE₁.wk.wk))

private theorem row_congr (J S X U : PTm n) (Δ : List (Fm PTm n)) (r r' : PTm n)
    (e : Δ ⊢[PRAAx] r ≐ r') (h : Δ ⊢[PRAAx] rightRow J S X U r) :
    Δ ⊢[PRAAx] rightRow J S X U r' := by
  ipra_transport h with [e] using [subst_rightRow]

theorem clear_append (J S X U A B : PTm n) (ha : Γ ⊢[PRAAx] clear J S X U A)
    (hb : Γ ⊢[PRAAx] clear J S X U B) : Γ ⊢[PRAAx] clear J S X U (append A B) := by
  ipra_enter [hi] with [ha,hb] using [subst_append,subst_clear]
  exact row_append _ (row_congr _ _ _ _) _ _ _ (fun j => clear_at _ _ _ _ _ j ha)
    (fun j => clear_at _ _ _ _ _ j hb) hi

def clearBlocks (inner : PR 2) (outer x N J S X U : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift N) ⟶ clear (Syn.shift J) (Syn.shift S) (Syn.shift X) (Syn.shift U)
    (block inner (Syn.shift outer) (Syn.shift x) (var 0)))

ipra_subst clearBlocks [Syn.subst_shift,Syn.shift_subst]

private theorem fold_row (inner : PR 2) (outer x N J S X U i : PTm n)
    (h : Γ ⊢[PRAAx] clearBlocks inner outer x N J S X U)
    (hi : Γ ⊢[PRAAx] lt i (length (fold inner outer x N))) :
    Γ ⊢[PRAAx] rightRow J S X U (entry (fold inner outer x N) i) := by
  refine Prf.impE ?_ hi
  ipra_qfind_upto N with
    (lt (Syn.shift i) (length (fold inner (Syn.shift outer) (Syn.shift x) (var 0))) ⟶
      rightRow (Syn.shift J) (Syn.shift S) (Syn.shift X) (Syn.shift U)
        (entry (fold inner (Syn.shift outer) (Syn.shift x) (var 0)) (Syn.shift i)))
    (⟨lt_QF _ _,trivial,trivial,trivial⟩) [subst_rightRow]
  · ipra_enter [hi0]
    ipra_rw [fold_zero inner outer x,empty_length] at hi0
    exact lt_zero_absurd _ hi0
  · ipra_step [ih,hlt]
    ipra_enter [hi1] with [ih,hlt]
    ipra_rw [fold_succ inner (Syn.shift outer) (Syn.shift x) (var 0)] at hi1
    ipra_rw [fold_succ inner (Syn.shift outer) (Syn.shift x) (var 0)] using [subst_rightRow]
    have live := lt_congr (.eqRefl _) (append_length _ _) hi1
    have hb := h.allOpen.wk.wk.wk.impE hlt
    ipra_rcases lt_or_le (Syn.shift i)
      (length (fold inner (Syn.shift outer) (Syn.shift x) (var 0))) as hl | hr
        with [ih,live,hb]
    · exact row_congr _ _ _ _ _ _ _ (append_left hl).eqSymm (ih.impE hl)
    · exact row_congr _ _ _ _ _ _ _ (append_right_at hr live).eqSymm ((clear_at _ _ _ _ _ _ hb).impE (offset_lt hr live))

theorem clear_fold (inner : PR 2) (outer x N J S X U : PTm n)
    (h : Γ ⊢[PRAAx] clearBlocks inner outer x N J S X U) :
    Γ ⊢[PRAAx] clear J S X U (fold inner outer x N) := by
  ipra_enter [hi] with [h] using [subst_fold,subst_clearBlocks]
  exact fold_row inner _ _ _ _ _ _ _ (var 0) h hi

private theorem off_mark (J S X U R : PTm n)
    (right : Γ ⊢[PRAAx] clear J S (leftSide J S X R) (heightSide S U R) R) :
    Γ ⊢[PRAAx] offSides J S (leftSide J S X R) (heightSide S U R) R := by
  ipra_enter [hi] with [right] using [subst_clear,subst_leftSide,subst_heightSide]
  exact marked_entry_off_sides _ _ _ _ _ (var 0) hi ((clear_at _ _ _ _ _ _ right).impE hi)

/-- Replace the global right-line hypothesis by a condition only at
crossings of the actual marked rectangle. -/
theorem marked_off_sides (J S X U R : PTm n)
    (right : Γ ⊢[PRAAx] clear J (markS S R) (markL J S X R) (markU S U R) R) :
    Γ ⊢[PRAAx] offSides J (markS S R) (markL J S X R) (markU S U R) R :=
  off_mark J (S*fine R) (monus (X*fine R) (succ (length R))) (U*fine R) R right

#print axioms of_off_sides
#print axioms clear_append
#print axioms clear_fold
#print axioms marked_off_sides

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourLocalRight
