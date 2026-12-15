import IPRADerivations.Algebra.FiniteSeries.ScalarPowerSeries
import IPRADerivations.Algebra.FiniteSeries.Indeterminate
import IPRADerivations.Algebra.FiniteSeries.JetRescale
import IPRADerivations.Algebra.FiniteSeries.CoefficientPowers

/-! # Substituting a parameter in a scalar series

For any scalar program, the series of aᵢ Xⁱ is the rescaling by X
of the series with coefficients aᵢ times the unit. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.SequenceComposition (sequence_eq_of_entries)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem power_mul_scalar_unit (q F R S X i a : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    Γ ⊢[PRAAx] coeffMul q F R S (coeffPower q F R S X i) (coeffScale q F a (coeffUnit q F R S)) ≐
      coeffScale q F a (coeffPower q F R S X i) := by
  have pos := le_trans Common.one_le_two hq
  refine (coeff_scalar_right _ _ _ _ _ _ _ pos hF).eqTrans ?_
  exact scalar_right_congr _ _ _ ((coeff_mul_comm _ _ _ _ _ _ pos hF).eqTrans
    (coeff_power_unit _ _ _ _ _ _ hq hF hR))

theorem rescale_scalar_power_series (f : PTm 2) (q F R S X N y : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    Γ ⊢[PRAAx] jetRescale q F R S N X (scalarPowerSeries f q F R S (coeffUnit q F R S) N y) ≐
      scalarPowerSeries f q F R S X N y := by
  refine sequence_eq_of_entries _ _ _ _ _ ?_
  ipra_enter [hi] with [hq,hF,hR] using [subst_jetRescale,subst_scalarPowerSeries,subst_coeffUnit,pw]
  refine (jet_rescale_at _ _ _ _ _ _ _ _ hi).eqTrans (Prf.eqTrans ?_
    (scalar_power_at _ _ _ _ _ _ _ _ _ hi).eqSymm)
  refine (mul_pair_congr _ _ _ _ (.eqRefl _) ((scalar_power_at _ _ _ _ _ _ _ _ _ hi).eqTrans
    (scalar_right_congr _ _ _ (coeff_unit_power _ _ _ _ _ hq hF hR)))).eqTrans ?_
  exact power_mul_scalar_unit _ _ _ _ _ _ _ hq hF hR

#print axioms power_mul_scalar_unit
#print axioms rescale_scalar_power_series

end LeanProofs.IPRA.Algebra.FiniteSeries
