import IPRADerivations.Algebra.FiniteSeries.FactorIteration
import IPRADerivations.Algebra.FiniteSeries.JetRescaleIteration
import IPRADerivations.Algebra.FiniteSeries.RescaleProducts
import IPRADerivations.Algebra.FiniteSeries.ProductFactors
import IPRADerivations.Algebra.FiniteSeries.PowerPeriod

/-! # Raise the speed of a factor identity to any power

If Y(zt) = Y(t)^m W(pt), the ith iterate still has just one
dilated factor. The exponent of Y is m^i. The calculation does
not require either m or p to be a unit. -/

set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem rescale_factor_step (q F R S N z p m Y W j V : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (act : Γ ⊢[PRAAx] jetRescale q F R S N z Y ≐
      jetMul q F R S N (jetPower q F R S N Y m) (jetDilation q F N p W)) :
    let mul := jetMul q F R S N
    let power := jetPower q F R S N
    let D := jetDilation q F N p
    let Z := jetRescale q F R S N z
    Γ ⊢[PRAAx] Z (mul (power Y j) (D V)) ≐ mul (power Y (m*j)) (D (mul (power W j) (Z V))) := by
  have pos := le_trans Common.one_le_two hq
  intro mul power D Z
  have left : Γ ⊢[PRAAx] Z (power Y j) ≐ mul (power Y (m*j)) (D (power W j)) := by
    refine (jet_rescale_power _ _ _ _ _ _ _ _ hq hF hR).eqTrans ?_
    refine (jet_power_congr _ _ _ _ _ act (.eqRefl j)).eqTrans ?_
    refine (jet_power_mul _ _ _ _ _ _ _ _ hq hF hR).eqTrans ?_
    exact jet_mul_congr _ _ _ _ _ (jet_power_power _ _ _ _ _ _ _ _ hq hF hR)
      (jet_dilation_power _ _ _ _ _ _ _ _ hq hF hR).eqSymm
  refine (jet_rescale_mul _ _ _ _ _ _ _ _ hq hF hR).eqTrans ?_
  refine (jet_mul_congr _ _ _ _ _ left (jet_rescale_dilation _ _ _ _ _ _ _ _ pos hF)).eqTrans ?_
  refine (jet_mul_assoc _ _ _ _ _ _ _ _ hq hF hR).eqTrans ?_
  exact jet_mul_congr _ _ _ _ _ (.eqRefl _) (jet_dilation_mul _ _ _ _ _ _ _ _ pos hF).eqSymm

theorem rescale_factor_power (q F R S N z p m Y W i : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (fixed : Γ ⊢[PRAAx] jetMul q F R S N Y (jetUnit q F R S N) ≐ Y)
    (act : Γ ⊢[PRAAx] jetRescale q F R S N z Y ≐
      jetMul q F R S N (jetPower q F R S N Y m) (jetDilation q F N p W)) :
    Γ ⊢[PRAAx] jetRescale q F R S N (coeffPower q F R S z i) Y ≐
      jetMul q F R S N (jetPower q F R S N Y (pw m i))
        (jetDilation q F N p (factorIteration q F R S N z m W i)) := by
  ipra_induct i using [subst_jetRescale,subst_coeffPower,subst_jetMul,subst_jetPower,
    subst_jetDilation,subst_factorIteration,pw]
  · have pos := le_trans Common.one_le_two hq
    refine (jet_rescale_power_zero _ _ _ _ _ _ _ hq hF hR fixed).eqTrans (fixed.eqSymm.eqTrans ?_)
    apply Prf.eqSymm
    ipra_rw [pw_zero,factor_iteration_zero] using [subst_jetMul,subst_jetPower,subst_jetDilation]
    exact jet_mul_congr _ _ _ _ _ (jet_first_power _ _ _ _ _ _ pos hF fixed)
      (jet_dilation_unit _ _ _ _ _ _ hq hF hR)
  · ipra_step [ih] with [hq,hF,hR,act] using [subst_jetRescale,subst_coeffPower,subst_jetMul,
      subst_jetPower,subst_jetDilation,subst_factorIteration,pw]
    refine (jet_rescale_power_succ _ _ _ _ _ _ _ _ hq hF hR).eqTrans ?_
    refine (jet_rescale_congr _ _ _ _ _ (.eqRefl _) ih).eqTrans ?_
    refine (rescale_factor_step _ _ _ _ _ _ _ _ _ _ _ _ hq hF hR act).eqTrans ?_
    ipra_rw [factor_iteration_succ,pw_succ] using [subst_jetMul,subst_jetPower,subst_jetDilation]
    exact jet_mul_congr _ _ _ _ _ (jet_power_congr _ _ _ _ _ (.eqRefl _) (mul_comm _ _)) (.eqRefl _)

#print axioms rescale_factor_step
#print axioms rescale_factor_power

end LeanProofs.IPRA.Algebra.FiniteSeries
