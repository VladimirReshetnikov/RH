import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplaySourceBox
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullGradeBudgetRecords

/-! Select the filling charge alone in the existing grade budget.
The determinant coefficient is zero and the row coefficient is one. -/

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplaySource

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem box_only (W s V : PTm n) :
    Γ ⊢[PRAAx] GradeBudget.columnPrice zero W zero one s V ≐ MinorBudget.boxCharge (entry W s) V := by
  unfold GradeBudget.columnPrice
  ipra_rw [zero_mul,one_mul,zero_add]

theorem power_grade_at (p W Q N T V d j : PTm n)
    (layout : Γ ⊢[PRAAx] slotLayout Q N T V d) (hj : Γ ⊢[PRAAx] lt j d) :
    Γ ⊢[PRAAx] inst2 costBody j (pairT (powers p W Q N) (pairT T V)) ≐
      pw p (inst2 GradeBudget.columnBody j (GradeBudget.columnData zero W zero one T V)) := by
  have slot := record_at Q N T V d j layout hj
  exact (cost_body_at _ _ _ _).eqTrans ((power_cost p W Q N (entry T j) (entry V j) slot).eqTrans
    (congrAp2 powF ((GradeBudget.column_at zero W zero one T V j).eqTrans
      (box_only W (entry T j) (entry V j))).eqSymm (.eqRefl _)))

theorem power_grade (p W Q N T V d : PTm n) (layout : Γ ⊢[PRAAx] slotLayout Q N T V d) :
    Γ ⊢[PRAAx] price (powers p W Q N) T V d ≐ pw p (GradeBudget.total zero W zero one T V d) := by
  unfold price GradeBudget.total
  refine prod_pw_of costBody GradeBudget.columnBody ?_
  ipra_enter [hj] with [layout] using [subst_slotLayout,subst_powers,GradeBudget.subst_columnData,subst_inst2]
  exact power_grade_at _ _ _ _ _ _ _ _ layout hj

#print axioms box_only
#print axioms power_grade_at
#print axioms power_grade

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplaySource
