import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorBudgetMass

/-! Construct the row factors as a three-index array of powers of
p. The actual setup already bounds both indices inside each site. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorBudget

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianRationalFiberVandermonde (table subst_table table_lookup)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open MinorSource (records repeatSite record_at)
open MinorAxis (setup subst_setup subst_sField subst_vField subst_qField subst_nField)
open MinorSite (count subst_count)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def powerEntry : PTm 3 :=
  visibleNat (pw (fstT (var 2)) (cell (sndT (var 2)) (var 0) (var 1)))

def powerRows : PTm 2 :=
  let b := fstT (var 1)
  let d := sndT (var 1)
  table powerEntry b b (pairT (fstT d) (entry (sndT d) (var 0)))

def powers (p W Q b : PTm n) := sequence powerRows Q (pairT b (pairT p W))
ipra_subst powers

theorem power_row (p W Q b s : PTm n) (hs : Γ ⊢[PRAAx] lt s Q) :
    Γ ⊢[PRAAx] entry (powers p W Q b) s ≐ table powerEntry b b (pairT p (entry W s)) := by
  refine (sequence_decode powerRows hs).eqTrans ?_
  ipra_eval [powerRows,subst_table,subst_entry]

theorem power_at (p W Q b s h i : PTm n)
    (hs : Γ ⊢[PRAAx] lt s Q) (hh : Γ ⊢[PRAAx] lt h b) (hi : Γ ⊢[PRAAx] lt i b) :
    Γ ⊢[PRAAx] cell (entry (powers p W Q b) s) h i ≐ visibleNat (pw p (cell (entry W s) h i)) := by
  ipra_rw [power_row p W Q b s hs] using [subst_cell]
  refine (table_lookup powerEntry _ _ _ _ _ hh hi).eqTrans ?_
  ipra_eval [powerEntry,subst_visibleNat,subst_cell]

theorem records_layout (D E V G C m Q b s : PTm n)
    (shape : Γ ⊢[PRAAx] setup (records D E V G C m Q b) D Q) (hs : Γ ⊢[PRAAx] lt s Q) :
    Γ ⊢[PRAAx] slotLayout Q b (repeatSite s (count D s)) (entry V s) (count D s) := by
  have h := (MinorAxis.setup_at _ _ _ _ shape hs).andE₁
  ipra_rw [record_at D E V G C m Q b s hs] at h using [subst_slotLayout,subst_sField,subst_vField,
    subst_qField,subst_nField]
  have a := (MinorAxis.fields_at (Γ := Γ) zero (entry E s) G C m Q b (repeatSite s (count D s))
    (entry V s)).andE₂.andE₂.andE₂.andE₂.andE₂
  unfold MinorSource.record at h
  ipra_rw [a.andE₁,a.andE₂.andE₁,a.andE₂.andE₂.andE₁,a.andE₂.andE₂.andE₂] at h using [subst_slotLayout]
  exact h

#print axioms power_row
#print axioms power_at
#print axioms records_layout

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorBudget
