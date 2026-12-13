import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorBudgetBill
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullRawOrderBudget

/-! Leave every unit of unused determinant and charge allowance
available to the exponential factors. This is an exact budget split. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorBudget

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def slack (V D I t w a : PTm n) := monus (I*t + V*D*w) (V*D*a)
ipra_subst slack

def remaining (V D I m g t w a y : PTm n) :=
  le (V*I*m) (V*g + V*D*y + slack V D I t w a)
ipra_subst remaining

theorem apply_slack (V D I m g t w a y : PTm n)
    (h : Γ ⊢[PRAAx] le (V*D*a) (I*t + V*D*w))
    (raw : Γ ⊢[PRAAx] remaining V D I m g t w a y) :
    Γ ⊢[PRAAx] RawOrder.budget V D I m g t w a y := by
  unfold RawOrder.budget
  unfold remaining slack at raw
  ipra_le sl raw with natEq (eq_add_of_le h)

theorem read_slack (V D I m g t w a y : PTm n)
    (h : Γ ⊢[PRAAx] le (V*D*a) (I*t + V*D*w))
    (pay : Γ ⊢[PRAAx] RawOrder.budget V D I m g t w a y) :
    Γ ⊢[PRAAx] remaining V D I m g t w a y := by
  unfold RawOrder.budget at pay
  unfold remaining slack
  ipra_le sl pay with -natEq (eq_add_of_le h)

#print axioms apply_slack
#print axioms read_slack

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorBudget
