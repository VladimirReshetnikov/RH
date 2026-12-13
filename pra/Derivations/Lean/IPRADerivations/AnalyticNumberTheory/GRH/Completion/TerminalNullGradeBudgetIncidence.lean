import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullGradeBudgetRecords

/-! The determinant part is a sum over sites and heights, weighted
by the number of selectors at each height. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.GradeBudget

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open MinorBudget (detBody siteBody site_at counts subst_counts counts_at bounded regroup price_height)
open MinorSite (count subst_count)
open MinorSource (records subst_records)
open MinorAxis (setup subst_setup)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def heightMatrix : PTm 3 :=
  cell (fstT (var 2)) (var 0) (var 1) * cell (sndT (var 2)) (var 0) (var 1)

def weighted (X K Q N : PTm n) := ap2 (sumF (oB heightMatrix)) Q (pairT N (pairT X K))
ipra_subst weighted

theorem height_at (X K s h : PTm n) :
    Γ ⊢[PRAAx] inst2 (rowB heightMatrix) h (pairT s (pairT X K)) ≐ cell X s h * cell K s h := by
  rw [inst2_rowB]
  ipra_eval [heightMatrix,subst_cell]

theorem incidence (X D V Q N s : PTm n)
    (hs : Γ ⊢[PRAAx] lt s Q) (size : Γ ⊢[PRAAx] bounded (entry V s) (count D s) N) :
    Γ ⊢[PRAAx] inst2 (siteBody detBody) s (pairT D (pairT X V)) ≐
      inst2 (oB heightMatrix) s (pairT N (pairT X (counts D V Q N))) := by
  refine (site_at detBody D X V s).eqTrans ((regroup _ _ _ _ size).eqTrans ?_)
  refine Prf.eqTrans ?_ (oB_at heightMatrix s N _).eqSymm
  apply sum_congr_bounded
  ipra_enter [hh] with [hs] using [subst_entry,subst_count,subst_counts]
  refine (price_height _ _ _ _).eqTrans (Prf.eqTrans ?_ (height_at _ _ _ _).eqSymm)
  exact congrMul (.eqRefl _) (counts_at _ _ _ _ _ _ hs hh).eqSymm

theorem regroup_cost (X D E V G C m Q b N : PTm n)
    (hb : Γ ⊢[PRAAx] le b N) (shape : Γ ⊢[PRAAx] setup (records D E V G C m Q b) D Q) :
    Γ ⊢[PRAAx] MinorBudget.total detBody D X V Q ≐ weighted X (counts D V Q N) Q N := by
  apply sum_congr_bounded
  ipra_enter [hs] with [hb,shape] using [subst_records,subst_setup,subst_counts]
  have layout := MinorBudget.records_layout _ _ _ _ _ _ _ _ _ shape hs
  exact incidence _ _ _ _ _ _ hs (MinorBudget.bounded_layout _ _ _ _ _ _ layout hb)

#print axioms height_at
#print axioms incidence
#print axioms regroup_cost

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.GradeBudget
