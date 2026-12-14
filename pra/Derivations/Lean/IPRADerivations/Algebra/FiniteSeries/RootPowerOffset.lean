import IPRADerivations.Algebra.FiniteSeries.RootPowerAction
import IPRADerivations.Algebra.FiniteSeries.FrobeniusGram

/-! # Rescale monomials of degree b + rI

Multiplying by X^b accounts for the offset b in the exponents.
The extra scalar v is independent of r. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem coeff_root_power_offset (q F R S p I U X b r : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (root : Γ ⊢[PRAAx] coeffPower q F R S X I ≐ coeffScale q F p U) :
    let pow := coeffPower q F R S
    Γ ⊢[PRAAx] pow X (b+r*I) ≐ coeffMul q F R S (coeffScale q F (pw p r) (pow X b)) (pow U r) := by
  have pos := le_trans Common.one_le_two hq
  refine (coeff_power_add _ _ _ _ _ _ _ hq hF hR).eqTrans ?_
  refine (mul_pair_congr _ _ _ _ (.eqRefl _)
    (coeff_root_power _ _ _ _ _ _ _ _ _ hq hF hR root)).eqTrans ?_
  exact (coeff_scalar_right _ _ _ _ _ _ _ pos hF).eqTrans (coeff_scalar_left _ _ _ _ _ _ _ pos).eqSymm

theorem jet_root_power_offset (q F R S N p I U X Y a b r v : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (root : Γ ⊢[PRAAx] coeffPower q F R S X I ≐ coeffScale q F p U) :
    let act := jetAct q F R S N
    let power := jetPower q F R S N
    let c := coeffScale q F (v * pw p r) (coeffMul q F R S (coeffPower q F R S U r) a)
    Γ ⊢[PRAAx] act (coeffPower q F R S X b) (act c (power Y (b+r*I))) ≐
      jetScale q F N v (act a (power (act X Y) (b+r*I))) := by
  have pos := le_trans Common.one_le_two hq
  refine (jet_act_pair _ _ _ _ _ _ _ _ hq hF hR).eqTrans ?_
  refine Prf.eqTrans ?_ (jet_scale_congr _ _ _ (.eqRefl _)
    ((jet_act_congr _ _ _ _ _ (.eqRefl _) (jet_act_power _ _ _ _ _ _ _ _ hq hF hR)).eqTrans
      (jet_act_pair _ _ _ _ _ _ _ _ hq hF hR)).eqSymm)
  refine Prf.eqTrans ?_ (jet_act_scaled_coeff _ _ _ _ _ _ _ _ pos)
  refine jet_act_congr _ _ _ _ _ ?_ (.eqRefl _)
  refine (coeff_scale_transfer _ _ _ _ _ _ _ _ pos hF).eqTrans ?_
  refine scalar_right_congr _ _ _ (Prf.eqTrans ?_ (coeff_mul_comm _ _ _ _ _ _ pos hF))
  refine (coeff_mul_assoc _ _ _ _ _ _ _ hq hF hR).eqSymm.eqTrans ?_
  exact mul_pair_congr _ _ _ _
    (coeff_root_power_offset _ _ _ _ _ _ _ _ _ _ hq hF hR root).eqSymm (.eqRefl _)

#print axioms coeff_root_power_offset
#print axioms jet_root_power_offset

end LeanProofs.IPRA.Algebra.FiniteSeries
