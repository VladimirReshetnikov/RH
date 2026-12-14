import IPRADerivations.Algebra.FiniteSeries.OffsetRescaleLeading

/-! # The actual leading coefficient after rescaling

When J is fixed by the unit, rescaling b z^m + W retains J b
at degree m and extracts X^I from the remainder of order I+m.
The formula holds even when m lies beyond the cutoff. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem rescaled_tail_coefficient (q F R S N X J m I b W : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (fixed : Γ ⊢[PRAAx] coeffMul q F R S (coeffUnit q F R S) J ≐ J)
    (gap : Γ ⊢[PRAAx] jetVanish q F N W (I+m)) :
    let H := jetAdd q F N (jetMonomial q F N m b) W
    Γ ⊢[PRAAx] rescaledTail q F R S N X J m H ≐ jetAdd q F N
      (jetMonomial q F N m (coeffMul q F R S J b))
      (jetAct q F R S N (coeffPower q F R S X I) (rescaledTail q F R S N X J (I+m) W)) := by
  have pos := le_trans Common.one_le_two hq
  refine (jet_act_congr _ _ _ _ _ (.eqRefl _) (offset_rescale_add _ _ _ _ _ _ _ _ _ pos)).eqTrans ?_
  refine (jet_act_add _ _ _ _ _ _ _ _ pos).eqTrans ?_
  refine jet_add_congr _ _ _ ?_ (rescaled_tail_gap _ _ _ _ _ _ _ _ _ _ hq hF hR gap)
  refine (offset_rescale_act _ _ _ _ _ _ _ _ _ hq hF hR).eqSymm.eqTrans ?_
  ipra_rw [jet_act_monomial _ _ _ _ _ _ _ _ pos] using [subst_offsetRescale]
  exact offset_rescale_monomial _ _ _ _ _ _ _ _
    ((coeff_mul_assoc _ _ _ _ _ _ _ hq hF hR).eqSymm.eqTrans
      (mul_pair_congr _ _ _ _ fixed (.eqRefl _)))

#print axioms rescaled_tail_coefficient

end LeanProofs.IPRA.Algebra.FiniteSeries
