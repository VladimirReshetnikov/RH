import IPRADerivations.Algebra.FiniteSeries.JetMapRescale
import IPRADerivations.Algebra.FiniteSeries.MapScalarPowerSeries

/-! # Transport an inverse and a univariate rescaling identity to a larger ring -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem coeff_map_inverse (φ : PTm 2) (Q D B T q F R S x w z : PTm n)
    (hom : Γ ⊢[PRAAx] coeffHom φ Q D B T q F R S x)
    (inv : Γ ⊢[PRAAx] coeffMul Q D B T w z ≐ coeffUnit Q D B T) :
    Γ ⊢[PRAAx] coeffMul q F R S (inst2 φ w x) (inst2 φ z x) ≐ coeffUnit q F R S :=
  (coeff_map_mul _ _ _ _ _ _ _ _ _ _ _ _ hom).eqSymm.eqTrans
    ((congrInst2 _ inv (.eqRefl _)).eqTrans hom.andE₂.andE₁)

theorem map_rescaled_series (φ f : PTm 2) (Q D B T q F R S x X Z N y z A : PTm n)
    (hom : Γ ⊢[PRAAx] coeffHom φ Q D B T q F R S x)
    (scal : Γ ⊢[PRAAx] homNatScale φ Q D q F x)
    (img : Γ ⊢[PRAAx] inst2 φ X x ≐ Z)
    (eq : Γ ⊢[PRAAx] jetRescale Q D B T N z A ≐ scalarPowerSeries f Q D B T X N y) :
    Γ ⊢[PRAAx] jetRescale q F R S N (inst2 φ z x) (jetMap φ N x A) ≐
      scalarPowerSeries f q F R S Z N y :=
  (jet_map_rescale _ _ _ _ _ _ _ _ _ _ _ _ _ hom).eqSymm.eqTrans
    ((jet_map_congr _ _ _ eq).eqTrans (jet_map_scalar_power_series _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hom scal img))

#print axioms coeff_map_inverse
#print axioms map_rescaled_series

end LeanProofs.IPRA.Algebra.FiniteSeries
