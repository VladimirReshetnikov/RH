import IPRADerivations.Algebra.FiniteSeries.OffsetRescaleTail
import IPRADerivations.Algebra.FiniteSeries.MonomialUnit
import IPRADerivations.Algebra.FiniteSeries.ActionAdd

/-! # The next gap after the leading nonlinear coefficient

If H = b z^m + W with W of order at least I+m and J b = 1, the
rescaled tail is z^m plus an explicit multiple of X^I. Neither
the leading term nor the remainder has to fit inside the cutoff. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem rescaled_tail_leading (q F R S N X J m b : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (inv : Γ ⊢[PRAAx] coeffMul q F R S J b ≐ coeffUnit q F R S) :
    Γ ⊢[PRAAx] rescaledTail q F R S N X J m (jetMonomial q F N m b) ≐
      jetMonomial q F N m (coeffUnit q F R S) := by
  have pos := le_trans Common.one_le_two hq
  refine (offset_rescale_act _ _ _ _ _ _ _ _ _ hq hF hR).eqSymm.eqTrans ?_
  have row := (jet_act_monomial q F R S N J m b pos).eqTrans (jet_monomial_congr _ _ _ (.eqRefl _) inv)
  ipra_rw [row] using [subst_offsetRescale]
  exact offset_rescale_monomial _ _ _ _ _ _ _ _ (unit_square _ _ _ _ hq hF hR)

theorem rescaled_tail_gap (q F R S N X J m I W : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (gap : Γ ⊢[PRAAx] jetVanish q F N W (I+m)) :
    Γ ⊢[PRAAx] rescaledTail q F R S N X J m W ≐
      jetAct q F R S N (coeffPower q F R S X I) (rescaledTail q F R S N X J (I+m) W) := by
  refine (offset_rescale_act _ _ _ _ _ _ _ _ _ hq hF hR).eqSymm.eqTrans ?_
  have low := jet_vanish_act q F R S N J W (I+m) gap
  refine (offset_rescale_extract _ _ _ _ _ _ _ _ _ hq hF hR (le_add_left _ _) low).eqTrans ?_
  exact jet_act_congr _ _ _ _ _ (coeff_power_congr _ _ _ _ (.eqRefl _) (add_monus _ _))
    (offset_rescale_act _ _ _ _ _ _ _ _ _ hq hF hR)

theorem rescaled_tail_expansion (q F R S N X J m I b W : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (inv : Γ ⊢[PRAAx] coeffMul q F R S J b ≐ coeffUnit q F R S)
    (gap : Γ ⊢[PRAAx] jetVanish q F N W (I+m)) :
    let H := jetAdd q F N (jetMonomial q F N m b) W
    Γ ⊢[PRAAx] rescaledTail q F R S N X J m H ≐ jetAdd q F N
      (jetMonomial q F N m (coeffUnit q F R S))
      (jetAct q F R S N (coeffPower q F R S X I) (rescaledTail q F R S N X J (I+m) W)) := by
  have pos := le_trans Common.one_le_two hq
  refine (jet_act_congr _ _ _ _ _ (.eqRefl _) (offset_rescale_add _ _ _ _ _ _ _ _ _ pos)).eqTrans ?_
  refine (jet_act_add _ _ _ _ _ _ _ _ pos).eqTrans ?_
  exact jet_add_congr _ _ _ (rescaled_tail_leading _ _ _ _ _ _ _ _ _ hq hF hR inv)
    (rescaled_tail_gap _ _ _ _ _ _ _ _ _ _ hq hF hR gap)

#print axioms rescaled_tail_leading
#print axioms rescaled_tail_gap
#print axioms rescaled_tail_expansion

end LeanProofs.IPRA.Algebra.FiniteSeries
