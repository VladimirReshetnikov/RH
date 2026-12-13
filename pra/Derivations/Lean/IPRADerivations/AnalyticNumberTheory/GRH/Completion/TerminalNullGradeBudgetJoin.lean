import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullGradeBudgetTrace

/-! The column total is additive on the actual simultaneous
concatenation of site labels and selectors. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.GradeBudget

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open MinorSource (join subst_join join_left join_right)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem column_congr (R W I L : PTm n) {s t v u : PTm n}
    (hs : Γ ⊢[PRAAx] s ≐ t) (hv : Γ ⊢[PRAAx] v ≐ u) :
    Γ ⊢[PRAAx] columnPrice R W I L s v ≐ columnPrice R W I L t u := by
  ipra_rw [hs,hv] using [subst_columnPrice]

theorem total_join (R W I L S V r T U u : PTm n) :
    Γ ⊢[PRAAx] total R W I L (join S r T u) (join V r U u) (r+u) ≐
      total R W I L S V r + total R W I L T U u := by
  refine (sum_split columnBody _ _ _).eqTrans (congrAdd ?_ ?_)
  · apply sum_congr_bounded
    ipra_enter [hj] using [subst_columnData,subst_join]
    refine (column_at _ _ _ _ _ _ _).eqTrans (Prf.eqTrans ?_ (column_at _ _ _ _ _ _ _).eqSymm)
    exact column_congr _ _ _ _ (join_left _ _ _ _ _ hj) (join_left _ _ _ _ _ hj)
  · apply sum_congr_bounded
    ipra_enter [hj] using [subst_columnData,subst_join]
    refine (inst2_offB_pair _ _ _ _).eqTrans ((column_at _ _ _ _ _ _ _).eqTrans
      (Prf.eqTrans ?_ (column_at _ _ _ _ _ _ _).eqSymm))
    exact column_congr _ _ _ _ (join_right _ _ _ _ _ hj) (join_right _ _ _ _ _ hj)

theorem total_empty (R W I L S V : PTm n) :
    Γ ⊢[PRAAx] total R W I L S V zero ≐ zero := sum_zero _ _

#print axioms column_congr
#print axioms total_join
#print axioms total_empty

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.GradeBudget
