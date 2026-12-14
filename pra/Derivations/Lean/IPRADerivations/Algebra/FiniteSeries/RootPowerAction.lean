import IPRADerivations.Algebra.FiniteSeries.ScalarNilpotence
import IPRADerivations.Algebra.FiniteSeries.Constants

/-! # Rescale monomials by a root of pU

A coefficient X with X^I = pU absorbs p^r U^r on a monomial
of degree rI. The root and the argument may both be unreduced. -/

set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem coeff_root_power (q F R S p I U X r : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (root : Γ ⊢[PRAAx] coeffPower q F R S X I ≐ coeffScale q F p U) :
    Γ ⊢[PRAAx] coeffPower q F R S X (r*I) ≐
      coeffScale q F (pw p r) (coeffPower q F R S U r) := by
  refine (coeff_power_congr _ _ _ _ (.eqRefl _) (mul_comm r I)).eqTrans ?_
  refine (coeff_power_mul _ _ _ _ _ _ _ hq hF hR).eqTrans ?_
  exact (coeff_power_congr _ _ _ _ root (.eqRefl _)).eqTrans
    (coeff_power_scaled _ _ _ _ _ _ _ hq hF hR)

theorem jet_root_power_action (q F R S N p I U X Y a r : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (root : Γ ⊢[PRAAx] coeffPower q F R S X I ≐ coeffScale q F p U) :
    let act := jetAct q F R S N
    let power := jetPower q F R S N
    Γ ⊢[PRAAx] act (coeffScale q F (pw p r)
      (coeffMul q F R S (coeffPower q F R S U r) a)) (power Y (r*I)) ≐
      act a (power (act X Y) (r*I)) := by
  have pos := le_trans Common.one_le_two hq
  refine Prf.eqSymm ((jet_act_congr _ _ _ _ _ (.eqRefl _)
    (jet_act_power _ _ _ _ _ _ _ _ hq hF hR)).eqTrans ?_)
  refine (jet_act_pair _ _ _ _ _ _ _ _ hq hF hR).eqTrans ?_
  refine jet_act_congr _ _ _ _ _ ?_ (.eqRefl _)
  refine (coeff_mul_comm _ _ _ _ _ _ pos hF).eqTrans ?_
  exact (mul_pair_congr _ _ _ _ (coeff_root_power _ _ _ _ _ _ _ _ _ hq hF hR root)
    (.eqRefl _)).eqTrans (coeff_scalar_left _ _ _ _ _ _ _ pos)

#print axioms coeff_root_power
#print axioms jet_root_power_action

end LeanProofs.IPRA.Algebra.FiniteSeries
