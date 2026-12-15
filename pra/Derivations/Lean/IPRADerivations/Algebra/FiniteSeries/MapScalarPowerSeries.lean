import IPRADerivations.Algebra.FiniteSeries.CoefficientPowers
import IPRADerivations.Algebra.FiniteSeries.DilationDescent
import IPRADerivations.Algebra.FiniteSeries.ScalarPowerSeries

/-! # Mapping a series with coefficients aᵢ Xⁱ

Keep the scalar program fixed. The coefficient rings and the base of
the powers may change, provided the map transports the base. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.SequenceComposition (sequence_eq_of_entries)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem jet_map_scalar_power_series (φ f : PTm 2) (Q D B T q F R S x X Z N y : PTm n)
    (hom : Γ ⊢[PRAAx] coeffHom φ Q D B T q F R S x)
    (scal : Γ ⊢[PRAAx] homNatScale φ Q D q F x)
    (img : Γ ⊢[PRAAx] inst2 φ X x ≐ Z) :
    Γ ⊢[PRAAx] jetMap φ N x (scalarPowerSeries f Q D B T X N y) ≐
      scalarPowerSeries f q F R S Z N y := by
  refine sequence_eq_of_entries _ _ _ _ _ ?_
  ipra_enter [hi] with [hom,scal,img] using
    [subst_coeffHom,subst_homNatScale,subst_inst2,subst_jetMap,subst_scalarPowerSeries]
  refine (jet_map_at _ _ _ _ _ hi).eqTrans ?_
  refine (congrInst2 _ (scalar_power_at _ _ _ _ _ _ _ _ _ hi) (.eqRefl _)).eqTrans ?_
  refine (coeff_map_scale _ _ _ _ _ _ _ _ _ (hom_nat_scale_at _ _ _ _ _ _ _ scal)).eqTrans ?_
  refine Prf.eqTrans ?_ (scalar_power_at _ _ _ _ _ _ _ _ _ hi).eqSymm
  exact scalar_right_congr _ _ _ ((coeff_map_power _ _ _ _ _ _ _ _ _ _ _ _ hom).eqTrans
    (coeff_power_congr _ _ _ _ img (.eqRefl _)))

#print axioms jet_map_scalar_power_series

end LeanProofs.IPRA.Algebra.FiniteSeries
