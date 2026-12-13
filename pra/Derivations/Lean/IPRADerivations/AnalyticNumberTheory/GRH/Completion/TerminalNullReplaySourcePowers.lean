import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplaySourcePrice
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorBudgetFees

/-! Encode natural p-power multipliers from the raw table of row
orders. Only indices in the given slot layout need any bounds. -/

set_option autoImplicit false
set_option maxHeartbeats 670000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplaySource

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open Primes (prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (sequence subst_sequence sequence_decode)
open GaussianRationalFiberVandermonde (table subst_table table_lookup)
open TerminalFillingKronecker (labelRange)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def powerCell : PTm 3 :=
  pw (fstT (var 2)) (cell (sndT (var 2)) (var 0) (var 1))

def powerSite : PTm 2 :=
  table powerCell (fstT (var 1)) (fstT (var 1))
    (pairT (fstT (sndT (var 1))) (entry (sndT (sndT (var 1))) (var 0)))

def powers (p W Q N : PTm n) :=
  sequence powerSite Q (pairT N (pairT p W))
ipra_subst powers

theorem power_site (p W Q N s : PTm n) (hs : Γ ⊢[PRAAx] lt s Q) :
    Γ ⊢[PRAAx] entry (powers p W Q N) s ≐ table powerCell N N (pairT p (entry W s)) := by
  refine (sequence_decode powerSite hs).eqTrans ?_
  ipra_eval [powerSite,subst_table,subst_entry]

theorem power_at (p W Q N s h b : PTm n)
    (hs : Γ ⊢[PRAAx] lt s Q) (hh : Γ ⊢[PRAAx] lt h N) (hb : Γ ⊢[PRAAx] lt b N) :
    Γ ⊢[PRAAx] cell (entry (powers p W Q N) s) h b ≐ pw p (cell (entry W s) h b) := by
  ipra_rw [power_site p W Q N s hs] using [subst_cell]
  refine (table_lookup powerCell _ _ _ _ _ hh hb).eqTrans ?_
  ipra_eval [powerCell,subst_cell,pw]

theorem powers_at (p W Q N s V j : PTm n)
    (slot : Γ ⊢[PRAAx] slotRecord Q N s V) (hj : Γ ⊢[PRAAx] lt j (sndT V)) :
    Γ ⊢[PRAAx] inst2 MinorSubst.weightBody j (pairT (entry (powers p W Q N) s) V) ≐
      pw p (inst2 MinorSubst.weightBody j (pairT (entry W s) V)) := by
  have hb : Γ ⊢[PRAAx] lt (entry (fstT V) j) N := by
    ipra_elim slot.andE₂.andE₂ at j with [hj] using [labelRange,subst_entry]
  exact (MinorSubst.weight_at _ _ _).eqTrans ((power_at p W Q N s _ _ slot.andE₁ slot.andE₂.andE₁ hb).eqTrans
    (congrAp2 powF (MinorSubst.weight_at _ _ _).eqSymm (.eqRefl _)))

#print axioms power_site
#print axioms power_at
#print axioms powers_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplaySource
