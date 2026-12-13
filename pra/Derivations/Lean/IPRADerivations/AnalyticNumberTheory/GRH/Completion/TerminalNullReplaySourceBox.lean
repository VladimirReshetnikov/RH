import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplaySourcePowers
import IPRADerivations.Foundations.ProductPowers

/-! The exponent of the column multiplier is the same boxCharge
that enters the valuation budget for this column. -/

set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplaySource

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem power_cost (p W Q N s V : PTm n)
    (slot : Γ ⊢[PRAAx] slotRecord Q N s V) :
    Γ ⊢[PRAAx] cost (powers p W Q N) s V ≐ pw p (MinorBudget.boxCharge (entry W s) V) := by
  unfold cost MinorBudget.boxCharge
  refine prod_pw_of MinorSubst.weightBody MinorSubst.weightBody ?_
  ipra_enter [hj] with [slot] using [subst_slotRecord,subst_powers,subst_entry,subst_inst2]
  exact powers_at _ _ _ _ _ _ _ slot hj

#print axioms power_cost

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplaySource
