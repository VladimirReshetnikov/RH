import IPRADerivations.Algebra.FiniteSeries.EvaluationMonomial
import IPRADerivations.Algebra.FiniteSeries.EvaluationProduct
import IPRADerivations.Algebra.FiniteSeries.PowerComposition
import IPRADerivations.Algebra.FiniteSeries.TaylorOrder

/-! # Vanishing and powers of a linear monomial under substitution

The first power of a jet includes multiplication by the unit. Keeping
that power explicit lets us evaluate at arbitrary codes. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem eval_jet_vanish (q F R S d N Z A a b : PTm n)
    (low : Γ ⊢[PRAAx] jetVanish q F N Z a)
    (vanish : Γ ⊢[PRAAx] jetVanish q F (succ d) A b)
    (hb : Γ ⊢[PRAAx] le b (succ d)) :
    Γ ⊢[PRAAx] jetVanish q F N (evalJet q F R S d N Z A) (a*b) := by
  refine taylor_at_vanish jetEntry _ _ _ _ _ _ _ _ _ _ low ?_
  ipra_enter [hi] with [vanish,hb] using [subst_jetVanish]
  exact (jet_entry _ _).eqTrans (jet_vanish_at _ _ _ _ _ _ vanish (lt_of_lt_of_le hi hb) hi)

theorem jet_first_power_act (q F R S N X Z : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    Γ ⊢[PRAAx] jetPower q F R S N (jetAct q F R S N X Z) one ≐
      jetAct q F R S N X (jetPower q F R S N Z one) := by
  have pos := le_trans Common.one_le_two hq
  refine (jet_power_succ _ _ _ _ _ _ zero).eqTrans ?_
  refine (jet_mul_comm _ _ _ _ _ _ _ pos hF).eqTrans ?_
  refine (jet_act_mul _ _ _ _ _ _ _ _ hq hF hR).eqTrans ?_
  refine jet_act_congr _ _ _ _ _ (.eqRefl _) ?_
  refine (jet_mul_comm _ _ _ _ _ _ _ pos hF).eqTrans ?_
  ipra_rw [jet_power_succ,jet_power_zero,jet_power_zero] using [subst_jetMul]

theorem eval_jet_linear_power (q F R S d N Z X i a : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (low : Γ ⊢[PRAAx] jetVanish q F N Z a) (cut : Γ ⊢[PRAAx] le N (a * succ d)) :
    Γ ⊢[PRAAx] evalJet q F R S d N Z (jetPower q F R S (succ d) (jetMonomial q F (succ d) one X) i) ≐
      jetPower q F R S N (jetAct q F R S N X Z) i := by
  have first := (eval_jet_monomial q F R S d N Z one X a hq hF hR low cut).eqTrans
    (jet_first_power_act _ _ _ _ _ _ _ hq hF hR).eqSymm
  refine (eval_jet_power _ _ _ _ _ _ _ _ _ _ hq hF hR low cut).eqTrans ?_
  refine (jet_power_congr _ _ _ _ _ first (.eqRefl _)).eqTrans ?_
  exact (jet_power_power _ _ _ _ _ _ _ _ hq hF hR).eqTrans
    (jet_power_congr _ _ _ _ _ (.eqRefl _) (one_mul i))

theorem eval_jet_first_power (q F R S d N Z X a : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (low : Γ ⊢[PRAAx] jetVanish q F N Z a) (cut : Γ ⊢[PRAAx] le N (a * succ d)) :
    Γ ⊢[PRAAx] evalJet q F R S d N Z (jetPower q F R S (succ d) (jetMonomial q F (succ d) one X) one) ≐
      jetPower q F R S N (jetAct q F R S N X Z) one :=
  eval_jet_linear_power q F R S d N Z X one a hq hF hR low cut

#print axioms eval_jet_vanish
#print axioms jet_first_power_act
#print axioms eval_jet_linear_power
#print axioms eval_jet_first_power

end LeanProofs.IPRA.Algebra.FiniteSeries
