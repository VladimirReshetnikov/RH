import IPRADerivations.Algebra.FiniteSeries.JetEuler
import IPRADerivations.Algebra.FiniteSeries.JetRescaleLinear
import IPRADerivations.Algebra.FiniteSeries.Indeterminate
import IPRADerivations.Algebra.FiniteSeries.MonomialRescale
import IPRADerivations.Algebra.FiniteSeries.MonomialUnit
import IPRADerivations.Algebra.FiniteSeries.RescaleProducts

/-! # Rescaling Euler velocity by a coefficient

Changing the variable z to X z transports an equation
E(T) = p z B(T) to E(T(X z)) = (p X z) B(T(X z)).
The coefficient action on z allows any representative of X. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem jet_rescale_indeterminate (q F R S N X : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    let z := indeterminateJet q F R S N
    Γ ⊢[PRAAx] jetRescale q F R S N X z ≐ jetAct q F R S N X z := by
  have pos := le_trans Common.one_le_two hq
  refine (jet_rescale_monomial _ _ _ _ _ _ _ _).eqTrans ?_
  refine Prf.eqTrans ?_ (jet_act_monomial _ _ _ _ _ _ _ _ pos).eqSymm
  refine jet_monomial_congr _ _ _ (.eqRefl _) ?_
  refine (coeff_mul_comm _ _ _ _ _ _ pos hF).eqTrans ((coeff_power_unit _ _ _ _ _ _ hq hF hR).eqTrans ?_)
  refine (coeff_power_succ _ _ _ _ _ zero).eqTrans ?_
  exact (mul_pair_congr _ _ _ _ (coeff_power_zero _ _ _ _ _) (.eqRefl _)).eqTrans
    (coeff_mul_comm _ _ _ _ _ _ pos hF)

theorem jet_euler_rescale_velocity (q F R S d N p X T B : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (euler : Γ ⊢[PRAAx] jetEuler q F N T ≐ jetScale q F N p
      (jetMul q F R S N (indeterminateJet q F R S N) (evalJet q F R S d N T B))) :
    let Z := jetAct q F R S N X (indeterminateJet q F R S N)
    let Y := jetRescale q F R S N X T
    Γ ⊢[PRAAx] jetEuler q F N Y ≐ jetMul q F R S N (jetScale q F N p Z) (evalJet q F R S d N Y B) := by
  have pos := le_trans Common.one_le_two hq
  refine (jet_euler_rescale _ _ _ _ _ _ _ pos hF).eqTrans ?_
  refine (jet_rescale_congr _ _ _ _ _ (.eqRefl _) euler).eqTrans ?_
  refine (jet_rescale_scale _ _ _ _ _ _ _ _ pos hF).eqTrans ?_
  refine Prf.eqTrans ?_ (jet_scale_mul _ _ _ _ _ _ _ _ pos).eqSymm
  refine jet_scale_congr _ _ _ (.eqRefl _) ((jet_rescale_mul _ _ _ _ _ _ _ _ hq hF hR).eqTrans ?_)
  exact jet_mul_congr _ _ _ _ _ (jet_rescale_indeterminate _ _ _ _ _ _ hq hF hR)
    (jet_rescale_eval _ _ _ _ _ _ _ _ _ hq hF hR)

#print axioms jet_rescale_indeterminate
#print axioms jet_euler_rescale_velocity

end LeanProofs.IPRA.Algebra.FiniteSeries
