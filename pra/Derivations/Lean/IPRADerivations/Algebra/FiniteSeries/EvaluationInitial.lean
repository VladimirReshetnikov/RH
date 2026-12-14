import IPRADerivations.Algebra.FiniteSeries.EvaluationConstant
import IPRADerivations.Algebra.FiniteSeries.CongruencePart

/-! # Recovering the constant term of an outer polynomial

Substitution at a series of positive order detects the reduced
constant term of the polynomial. Its raw code need not be fixed
by the coefficient unit. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem jet_act_unit_vanish_of_eval (q F R S d Y g : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hF : Γ ⊢[PRAAx] le one F)
    (low : Γ ⊢[PRAAx] jetVanish q F (succ d) Y one)
    (init : Γ ⊢[PRAAx] entry (evalJet q F R S d (succ d) Y g) zero ≐ coeffZero q F) :
    Γ ⊢[PRAAx] jetVanish q F (succ d) (jetAct q F R S (succ d) (coeffUnit q F R S) g) one := by
  refine jet_vanish_of_constant _ _ _ _ ?_
  refine (jet_act_at _ _ _ _ _ _ _ _ (Common.one_le_succ d)).eqTrans ?_
  refine (coeff_mul_comm _ _ _ _ _ _ hq hF).eqTrans ?_
  exact (eval_jet_constant _ _ _ _ _ _ _ hq low).eqSymm.eqTrans init

#print axioms jet_act_unit_vanish_of_eval

end LeanProofs.IPRA.Algebra.FiniteSeries
