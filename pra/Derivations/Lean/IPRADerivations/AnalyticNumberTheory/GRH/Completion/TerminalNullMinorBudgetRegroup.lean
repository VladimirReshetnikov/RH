import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorBudgetMultiplicity
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesLiftDirection

/-! Exchange columns and heights. Each column occurs in exactly the
row indexed by its own height. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorBudget

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem price_single (t a h : PTm n) :
    Γ ⊢[PRAAx] eqb h a * entry t h ≐ eqb a h * entry t a := by
  refine Prf.eqTrans ?_ (congrMul (EulerProduct.eqb_comm' h a) (.eqRefl _))
  ipra_cases (eq_or_ne h a) as [eq,ne]
  · exact congrMul (.eqRefl _) (entry_congr (.eqRefl _) eq)
  ipra_rw [eqb_of_ne ne,zero_mul,zero_mul]

theorem price_column (t V N j : PTm n) (h : Γ ⊢[PRAAx] lt (sndT (entry V j)) N) :
    Γ ⊢[PRAAx] inst2 (pB priceMatrix) j (pairT N (pairT t V)) ≐
      inst2 detBody j (pairT t V) := by
  refine (pB_at priceMatrix j N _).eqTrans (Prf.eqTrans ?_ (determinant_at t V j).eqSymm)
  apply sum_point _ _ _ _ _ h
  ipra_enter [_hi] using [subst_entry]
  exact (price_col _ _ _ _).eqTrans (price_single _ _ _)

def bounded (V r N : PTm n) := Fm.all (lt (var 0) (Syn.shift r) ⟶
  lt (sndT (entry (Syn.shift V) (var 0))) (Syn.shift N))
ipra_subst bounded [Syn.subst_shift,Syn.shift_subst]

theorem regroup (t V r N : PTm n) (h : Γ ⊢[PRAAx] bounded V r N) :
    Γ ⊢[PRAAx] localSum detBody t V r ≐
      ap2 (sumF (oB priceMatrix)) N (pairT r (pairT t V)) := by
  refine Prf.eqTrans ?_ (fubini priceMatrix N r (pairT t V)).eqSymm
  apply sum_congr_bounded
  ipra_enter [hj]
  exact (price_column _ _ _ _ (h.allOpen.wk.impE hj)).eqSymm

#print axioms price_single
#print axioms price_column
#print axioms regroup

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorBudget
