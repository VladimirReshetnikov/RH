import IPRADerivations.Foundations.StandardModel.StandardArithmetic
import IPRADerivations.Foundations.StandardModel.StandardNumeralEvaluation

/-! # Proving equalities and inequalities of closed terms by evaluation -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.StandardClosedOrder

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.StandardArithmetic (eval_monus eval_zero)
open StandardNumeralEvaluation (prove_eq_at_numerals)

/-- Substituting the empty valuation leaves both closed terms unchanged. -/
theorem prove_closed_eq (X Y : PTm 0) (h : termValue X Fin.elim0 = termValue Y Fin.elim0) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] X ≐ Y := by
  have empty : (fun i => num ((Fin.elim0 : Fin 0 → ℕ) i) : Fin 0 → PTm 0) = Syn.var :=
    funext fun i => i.elim0
  have checked := prove_eq_at_numerals X Y Fin.elim0 h
  rwa [empty, Syn.subst_id, Syn.subst_id] at checked

/-- An inequality between two closed terms can be proved from their exact
natural values by evaluating the truncated subtraction. -/
theorem prove_closed_le (X Y : PTm 0) (h : termValue X Fin.elim0 ≤ termValue Y Fin.elim0) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] le X Y := by
  apply prove_closed_eq (monus X Y) zero
  rw [eval_monus, eval_zero, Nat.sub_eq_zero_of_le h]

end LeanProofs.IPRA.Foundations.StandardClosedOrder
