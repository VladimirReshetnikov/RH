import IPRADerivations.Algebra.FiniteSeries.EvaluationMonomial
import IPRADerivations.Algebra.FiniteSeries.MonomialOrder
import IPRADerivations.Algebra.FiniteSeries.VanishingSums

/-! # Evaluating a truncated power of the indeterminate

For an argument of positive order the omitted monomials of degree
above the cutoff evaluate to zero. The unit coefficient acts trivially
on every power, including the zeroth. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem eval_jet_monomial_truncated (q F R S d m Y : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (low : Γ ⊢[PRAAx] jetVanish q F (succ d) Y one) :
    Γ ⊢[PRAAx] evalJet q F R S d (succ d) Y (jetMonomial q F (succ d) m (coeffUnit q F R S)) ≐
      jetPower q F R S (succ d) Y m := by
  have cut := le_congr (.eqRefl _) (one_mul (succ d)).eqSymm (le_refl (Γ := Γ) _)
  refine (eval_jet_monomial _ _ _ _ _ _ _ _ _ _ hq hF hR low cut).eqTrans ?_
  exact (jet_const_mul _ _ _ _ _ _ _ (le_trans Common.one_le_two hq)).eqSymm.eqTrans
    (jet_power_unit _ _ _ _ _ _ _ hq hF hR)

theorem jet_monomial_vanish_of_le (q F N m H a : PTm n) (hm : Γ ⊢[PRAAx] le a m) :
    Γ ⊢[PRAAx] jetVanish q F N (jetMonomial q F N m H) a :=
  jet_vanish_weaken _ _ _ _ _ _ (jet_monomial_vanish _ _ _ _ _) hm

#print axioms eval_jet_monomial_truncated
#print axioms jet_monomial_vanish_of_le

end LeanProofs.IPRA.Algebra.FiniteSeries
