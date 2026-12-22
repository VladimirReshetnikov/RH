import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullGradeBudgetBoxTotals
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullStageTotals
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullChoiceColumns

/-! # The exact degree contributed by the stage histogram

The long columns all have height one. Higher columns contribute
their full box counts. The comparison needed for a lower bound
on the degree runs from the proposed counts to the observed ones. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.GradeBudget

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open TerminalNullChoice (singletons lowBoxes low singleton_at box_at
  subst_singletons subst_lowBoxes)
open TerminalNullChoice.Stage (table level baseShift boxOffset column_reads table_at
  subst_table subst_level subst_baseShift subst_boxOffset)
open MinorSource (records degree)
open MinorAxis (setup)
open MinorBudget (counts)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem box_split (h c : PTm n) :
    Γ ⊢[PRAAx] h*c ≐ TerminalNullChoice.singleton zero h*c + h*(low h*c) := by
  unfold TerminalNullChoice.singleton low
  ipra_rw [eqb_of_eq (.eqRefl zero)]
  ipra_cases (eq_or_ne h one) as [yes,no]
  · ipra_rw! [yes,eqb_of_eq (.eqRefl one),monus_self]
  · ipra_rw! [eqb_of_ne no,monus_zero]

private theorem boxes_prefix (K Q N s m : PTm n) (hs : Γ ⊢[PRAAx] lt s Q)
    (hm : Γ ⊢[PRAAx] le m N) :
    Γ ⊢[PRAAx] ap2 (sumF (rowB heightMatrix)) m (pairT s (pairT (sums (unitRows Q N) Q N) K)) ≐
      singletons zero (entry K s) m + lowBoxes (entry K s) m := by
  unfold singletons lowBoxes
  ipra_sum_lin on m [hh] with [hs,hm] using [subst_unitRows,subst_sums,subst_entry]
  rw [box_at]
  ipra_rw [height_at,unit_sum_at _ _ _ _ hs (lt_of_lt_of_le hh hm),singleton_at]
  exact box_split _ _

theorem boxes_at (K Q N s : PTm n) (hs : Γ ⊢[PRAAx] lt s Q) :
    let X := sums (unitRows Q N) Q N
    Γ ⊢[PRAAx] inst2 (oB heightMatrix) s (pairT N (pairT X K)) ≐
      singletons zero (entry K s) N + lowBoxes (entry K s) N := by
  dsimp only
  exact (oB_at _ _ _ _).eqTrans (boxes_prefix K Q N s N hs (le_refl _))

theorem stage_mass (A W m h j g Q : PTm n)
    (hm : Γ ⊢[PRAAx] lt one m) (hh : Γ ⊢[PRAAx] le one h)
    (room : Γ ⊢[PRAAx] le (baseShift m h) (succ two*g)) :
    Γ ⊢[PRAAx] boxMass (table A W m h j g Q) Q (level m h j) ≐
      boxTotal A W m (boxOffset m h j g) Q := by
  unfold boxMass weighted boxTotal
  apply sum_congr_bounded
  ipra_enter [hs] with [hm,hh,room] using [subst_unitRows,subst_sums,subst_table,subst_level,
    subst_baseShift,subst_boxOffset]
  ipra_rw [boxes_at _ _ _ _ hs,table_at _ _ _ _ _ _ _ _ hs,box_row_at] using
    [subst_singletons,subst_lowBoxes]
  ipra_scope s sh Δ shifting [A,W,j,g]
  have read := column_reads (entry A' s) (entry W' s) _ _ j' g' zero hm hh room
  exact congrAdd (read.andE₁.eqTrans ((congrMul (.eqRefl _) (eqb_of_eq (.eqRefl zero))).eqTrans
    (Common.mul_one_right _))) read.andE₂.andE₂

/-- A one-sided comparison suffices when the observed records
contain at least the prescribed multiplicity at each height. -/
theorem stage_degree_le (A W m h j g D E V G C t Q b : PTm n)
    (hm : Γ ⊢[PRAAx] lt one m) (hh : Γ ⊢[PRAAx] le one h)
    (room : Γ ⊢[PRAAx] le (baseShift m h) (succ two*g))
    (hb : Γ ⊢[PRAAx] le b (level m h j))
    (shape : Γ ⊢[PRAAx] setup (records D E V G C t Q b) D Q)
    (cover : Γ ⊢[PRAAx] enough (table A W m h j g Q) (counts D V Q (level m h j)) Q (level m h j)) :
    Γ ⊢[PRAAx] le (boxTotal A W m (boxOffset m h j g) Q) (degree (records D E V G C t Q b) D Q) :=
  le_congr (stage_mass _ _ _ _ _ _ _ hm hh room)
    (degree_counts _ _ _ _ _ _ _ _ _ hb shape).eqSymm
    (compare_counts _ _ _ _ _ cover)

#print axioms boxes_at
#print axioms stage_mass
#print axioms stage_degree_le

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.GradeBudget
