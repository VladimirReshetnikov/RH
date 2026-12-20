import IPRADerivations.Foundations.StandardModel.StandardArithmetic
import IPRADerivations.Foundations.StandardModel.StandardNumeralEvaluation

/-! # Proving inequalities of closed terms by evaluation -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.StandardClosedOrder

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.StandardArithmetic (eval_monus)
open StandardNumeralEvaluation (term_value_eq_ev)

/-- An inequality between two closed terms can be proved from their exact
natural values by evaluating the truncated subtraction. -/
theorem prove_closed_le (X Y : PTm 0) (h : termValue X Fin.elim0 ≤ termValue Y Fin.elim0) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] le X Y := by
  have checked := eval_closed (monus X Y)
  rw [← term_value_eq_ev, eval_monus, Nat.sub_eq_zero_of_le h] at checked
  exact checked

end LeanProofs.IPRA.Foundations.StandardClosedOrder
