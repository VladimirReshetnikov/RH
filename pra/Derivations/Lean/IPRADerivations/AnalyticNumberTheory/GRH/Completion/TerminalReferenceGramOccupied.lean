import IPRADerivations.Core.InductTactics
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SourceCoefficientReductionFibre
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Families.TerminalSourceFamilyRowOrder
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Families.TerminalSourceFamilyRowColours

/-! A filling in a cell lists strictly increasing rows of each
required colour. Count these rows in the corresponding fibre. -/

set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalReferenceGram

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open SourceCoefficientReductionFibre (fibreSize subst_fibreSize fibre_size_mono fibre_size_succ_of_colour)
open TerminalSourceFamilyTable (familyAt tableSize columns subst_tableSize subst_columns)
open TerminalSourceFamilyRowBounds (subst_familyAt tableRowHeight subst_tableRowHeight
  table_rows_below table_rows_below_at)
open TerminalSourceFamilyRowColours (table_rows_have_colour table_rows_have_colour_at)
open TerminalSourceFamilyRowOrder (table_rows_ordered table_rows_ordered_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable (S q c t j : PTm n)

private theorem count_next (S j u v k : PTm n)
    (colour : Γ ⊢[PRAAx] entry (TerminalSourceFamilyTable.rowColours S) u ≐
      entry (TerminalSourceFamilyTable.columnColours S) j)
    (hu : Γ ⊢[PRAAx] lt u v) (ih : Γ ⊢[PRAAx] le k (fibreSize S u j)) :
    Γ ⊢[PRAAx] le (succ k) (fibreSize S v j) :=
  le_trans (le_congr (.eqRefl _) (fibre_size_succ_of_colour S u j colour).eqSymm
    (Order.succ_le_succ ih)) (fibre_size_mono S (succ u) v j hu)

theorem preceding_rows (a : PTm n) (hc : Γ ⊢[PRAAx] lt c (tableSize S))
    (ht : Γ ⊢[PRAAx] lt t (length (familyAt S q c)))
    (hj : Γ ⊢[PRAAx] lt j (columns S)) (ha : Γ ⊢[PRAAx] lt a (tableRowHeight S c j)) :
    Γ ⊢[PRAAx] le a (fibreSize S (entry (entry (entry (familyAt S q c) t) j) a) j) := by
  ipra_induct_upto a using [subst_entry,subst_fibreSize,subst_familyAt]
  · exact zero_le _
  · ipra_step [ih,hlt] with [hc,ht,hj,ha] using
      [subst_familyAt,subst_length,subst_tableSize,subst_columns,subst_tableRowHeight]
    have colour := table_rows_have_colour_at _ _ _ _ _ _ (table_rows_have_colour _ _)
      hc ht hj (lt_of_lt_of_le hlt (le_of_lt ha))
    have order := table_rows_ordered_at _ _ _ _ _ _ _ (table_rows_ordered _ _)
      hc ht hj (Order.lt_succ_of_le (le_refl _)) (lt_of_le_of_lt hlt ha)
    exact count_next _ _ _ _ _ colour order ih

theorem column_fits (hc : Γ ⊢[PRAAx] lt c (tableSize S))
    (ht : Γ ⊢[PRAAx] lt t (length (familyAt S q c)))
    (hj : Γ ⊢[PRAAx] lt j (columns S)) :
    Γ ⊢[PRAAx] le (tableRowHeight S c j) (fibreSize S q j) := by
  ipra_cases (zero_or_succ (tableRowHeight S c j)) as [hz,hs] with [hc,ht,hj]
  · exact le_congr hz.eqSymm (.eqRefl _) (zero_le _)
  · have ha := Common.pred_lt hs
    have below := table_rows_below_at _ _ _ _ _ _ (table_rows_below _ _) hc ht hj ha
    have colour := table_rows_have_colour_at _ _ _ _ _ _ (table_rows_have_colour _ _) hc ht hj ha
    exact le_congr hs.eqSymm (.eqRefl _) (count_next _ _ _ _ _ colour below
      (preceding_rows _ _ _ _ _ _ hc ht hj ha))

#print axioms preceding_rows
#print axioms column_fits

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalReferenceGram
