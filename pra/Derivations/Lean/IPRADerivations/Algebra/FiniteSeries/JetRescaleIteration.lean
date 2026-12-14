import IPRADerivations.Algebra.FiniteSeries.RescaleIteration
import IPRADerivations.Algebra.FiniteSeries.JetRescaleLinear

/-! # Iterating coefficient rescaling on ordinary jets

Rescaling commutes with natural dilation at every entry. Its powers
act by iterated rescaling, with the unit law required only at zero.
-/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.SequenceComposition (sequence_eq_of_entries)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem jet_rescale_dilation (q F R S N z p W : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hF : Γ ⊢[PRAAx] le one F) :
    Γ ⊢[PRAAx] jetRescale q F R S N z (jetDilation q F N p W) ≐
      jetDilation q F N p (jetRescale q F R S N z W) := by
  refine sequence_eq_of_entries _ _ _ _ _ ?_
  ipra_enter [hi] with [hq,hF] using [subst_jetRescale,subst_jetDilation]
  refine (jet_rescale_at _ _ _ _ _ _ _ _ hi).eqTrans (Prf.eqTrans ?_ (jet_dilation_at _ _ _ _ _ _ hi).eqSymm)
  refine (mul_pair_congr _ _ _ _ (.eqRefl _) (jet_dilation_at _ _ _ _ _ _ hi)).eqTrans ?_
  exact (coeff_scalar_right _ _ _ _ _ _ _ hq hF).eqTrans
    (scalar_right_congr _ _ _ (jet_rescale_at _ _ _ _ _ _ _ _ hi).eqSymm)

theorem jet_rescale_power_zero (q F R S N z Y : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (fixed : Γ ⊢[PRAAx] jetMul q F R S N Y (jetUnit q F R S N) ≐ Y) :
    Γ ⊢[PRAAx] jetRescale q F R S N (coeffPower q F R S z zero) Y ≐ Y := by
  have pos := le_trans Common.one_le_two hq
  refine (jet_rescale_congr _ _ _ _ _ (coeff_power_zero _ _ _ _ _) (.eqRefl _)).eqTrans ?_
  refine (jet_rescale_unit _ _ _ _ _ _ hq hF hR).eqTrans ?_
  exact (jet_const_mul _ _ _ _ _ _ _ pos).eqSymm.eqTrans
    ((jet_mul_comm _ _ _ _ _ _ _ pos hF).eqTrans fixed)

theorem jet_rescale_power_succ (q F R S N z r Y : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    Γ ⊢[PRAAx] jetRescale q F R S N (coeffPower q F R S z (succ r)) Y ≐
      jetRescale q F R S N z (jetRescale q F R S N (coeffPower q F R S z r) Y) := by
  refine (jet_rescale_congr _ _ _ _ _ ?_ (.eqRefl _)).eqTrans (jet_rescale_comp _ _ _ _ _ _ _ _ hq hF hR)
  exact (coeff_power_succ _ _ _ _ _ _).eqTrans (coeff_mul_comm _ _ _ _ _ _ (le_trans Common.one_le_two hq) hF)

#print axioms jet_rescale_dilation
#print axioms jet_rescale_power_zero
#print axioms jet_rescale_power_succ

end LeanProofs.IPRA.Algebra.FiniteSeries
