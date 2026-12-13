import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullGradeBudgetComparison

/-! Read the unrounded matrix price from the same common basis
and the same rows as the original network. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.GradeBudget

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (table subst_table table_lookup)
open MinorBudget (rowEntry rowCosts subst_rowCosts)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def frameRows (p F S m J U M K A B E N r Q : PTm n) :=
  table rowEntry Q N (networkData p F S m J U M K A B E N r)
ipra_subst frameRows [subst_networkData]

theorem frame_rows_at (p F S m J U M K A B E N r Q s h : PTm n)
    (hs : Γ ⊢[PRAAx] lt s Q) (hh : Γ ⊢[PRAAx] lt h N) :
    Γ ⊢[PRAAx] cell (frameRows p F S m J U M K A B E N r Q) s h ≐
      rowCosts p F S m J U M K A B E N r s h := by
  refine (table_lookup rowEntry _ _ _ _ _ hs hh).eqTrans ?_
  ipra_eval [rowEntry,networkData,siteData,subst_rowCosts]

theorem frame_order (p F S m J U M K A B E N r Q s h : PTm n)
    (hs : Γ ⊢[PRAAx] lt s Q) (hh : Γ ⊢[PRAAx] lt h N) :
    Γ ⊢[PRAAx] cell (sums (frameRows p F S m J U M K A B E N r Q) Q N) s h ≐
      networkFrame p F S m J U M K A B E N r s h := by
  refine (sums_at _ _ _ _ _ hs hh).eqTrans ?_
  exact congrAp2 (sumF weightBody) (.eqRefl _) (frame_rows_at p F S m J U M K A B E N r Q s h hs hh)

theorem frame_cost (p F S m J U M K A B E N r Q : PTm n) :
    Γ ⊢[PRAAx] weighted (sums (frameRows p F S m J U M K A B E N r Q) Q N) K Q N ≐
      networkCosts p F S m J U M K A B E N r Q := by
  apply sum_congr_bounded
  ipra_enter [hs] using [subst_sums,subst_frameRows,subst_networkData]
  refine (oB_at heightMatrix _ _ _).eqTrans (Prf.eqTrans ?_ (oB_at networkMatrix _ _ _).eqSymm)
  apply sum_congr_bounded
  ipra_enter [hh] with [hs] using [subst_sums,subst_frameRows,subst_networkData]
  refine (height_at _ _ _ _).eqTrans (Prf.eqTrans ?_ (network_at _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).eqSymm)
  exact congrMul (frame_order _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hs hh) (.eqRefl _)

#print axioms frame_rows_at
#print axioms frame_order
#print axioms frame_cost

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.GradeBudget
