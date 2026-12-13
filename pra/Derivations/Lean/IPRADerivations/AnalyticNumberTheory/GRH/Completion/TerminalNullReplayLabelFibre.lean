import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplayLabelPrefix

/-! Recover the common global row of a local coordinate directly from the diagonal
label table, including for non-identity fibre words. -/

set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplayLabel

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open TerminalBorderingSelectedLabel (paired_prefix_at)
open SourceCoefficientReductionSemiDiagram (fibre_sound_at)
open TerminalBorderingColumns (input_column_count)
open MinorSite (count radix)
open MinorAxis (setup)
open MinorSource (records)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def globalRow (E s r : PTm n) := fstT (cell (entry (entry E s) s) r zero)
ipra_subst globalRow

variable (D E V G C m Q b s j r : PTm n)
    (shape : Γ ⊢[PRAAx] setup (records D E V G C m Q b) D Q)
    (hs : Γ ⊢[PRAAx] lt s Q) (hj : Γ ⊢[PRAAx] lt j (count D s))
    (ok : Γ ⊢[PRAAx] (tupleFamily D s).valid)
    (hr : Γ ⊢[PRAAx] lt r m)
include shape hs hj ok hr

theorem global_row_at :
    Γ ⊢[PRAAx] globalRow E s r ≐ entry (entry (tupleFamily D s).fibres j) r :=
  ((paired_prefix_at _ _ _ r zero (prefix_pairs _ _ _ _ _ _ _ _ _ _ shape hs hj ok)
    hr (le_trans (Common.one_le_succ r) hr)).fstE)

theorem global_row_label (k : PTm n) (hc : Γ ⊢[PRAAx] lt k m) :
    Γ ⊢[PRAAx] cell (entry (entry E s) s) r k ≐ pairT (globalRow E s r) k :=
  (paired_prefix_at _ _ _ r k (prefix_pairs _ _ _ _ _ _ _ _ _ _ shape hs hj ok) hr hc).eqTrans
    (congrPairT (global_row_at _ _ _ _ _ _ _ _ _ _ _ shape hs hj ok hr).eqSymm (.eqRefl _))

theorem global_row_bound (limited : Γ ⊢[PRAAx] le (tupleFamily D s).rank m) :
    Γ ⊢[PRAAx] lt (globalRow E s r) m := by
  have dim := (prefix_fields _ _ _ _ _ _ _ _ _ _ shape hs hj).andE₁
  have bound := (fibre_sound_at _ _ _ _ j r ok.andE₂.andE₂.andE₂.andE₂
    (lt_congr (.eqRefl j) (input_column_count _ _ _ _ _) hj)
    (lt_congr (.eqRefl r) dim.eqSymm hr)).andE₁
  exact lt_congr (global_row_at _ _ _ _ _ _ _ _ _ _ _ shape hs hj ok hr).eqSymm (.eqRefl _)
    (lt_of_lt_of_le bound limited)

#print axioms global_row_at
#print axioms global_row_label
#print axioms global_row_bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplayLabel
