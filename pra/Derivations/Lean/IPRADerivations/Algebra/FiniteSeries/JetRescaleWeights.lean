import IPRADerivations.Algebra.FiniteSeries.RescaleIteration
import IPRADerivations.Algebra.FiniteSeries.RescaleProducts
import IPRADerivations.Algebra.FiniteSeries.JetRescaleAction
import IPRADerivations.Algebra.FiniteSeries.JetRescaleLinear

/-! # Rescaling weighted powers of finite series

A substitution by a scalar commutes with a second scalar substitution
and with taking an arbitrary power followed by coefficient and natural
scalar actions. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem jet_rescale_comm (q F R S N z w A : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    let D := jetRescale q F R S N
    Γ ⊢[PRAAx] D z (D w A) ≐ D w (D z A) :=
  (jet_rescale_comp _ _ _ _ _ z w A hq hF hR).eqSymm.eqTrans
    ((jet_rescale_congr _ _ _ _ _ (coeff_mul_comm _ _ _ _ _ _ (le_trans Common.one_le_two hq) hF)
      (.eqRefl _)).eqTrans (jet_rescale_comp _ _ _ _ _ w z A hq hF hR))

theorem jet_rescale_weighted_power (q F R S N z b u A i : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    let P := fun T => jetScale q F N b (jetAct q F R S N u (jetPower q F R S N T i))
    let D := jetRescale q F R S N z
    Γ ⊢[PRAAx] D (P A) ≐ P (D A) := by
  refine (jet_rescale_scale _ _ _ _ _ _ _ _ (le_trans Common.one_le_two hq) hF).eqTrans ?_
  refine jet_scale_congr _ _ _ (.eqRefl _) ?_
  exact (jet_rescale_act _ _ _ _ _ _ _ _ hq hF hR).eqTrans
    (jet_act_congr _ _ _ _ _ (.eqRefl _) (jet_rescale_power _ _ _ _ _ _ _ _ hq hF hR))

#print axioms jet_rescale_comm
#print axioms jet_rescale_weighted_power

end LeanProofs.IPRA.Algebra.FiniteSeries
