import IPRADerivations.Algebra.FiniteSeries.RescaleEvaluation

/-! # Rescaling ordinary jets, products and powers

Specialize the offset laws at offset zero. No lower bound on
the order of the input is required. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.SequenceComposition (sequence_eq_of_entries)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

private theorem vanish_below_zero (q F N T : PTm n) :
    Γ ⊢[PRAAx] jetVanish q F N T zero := by
  unfold jetVanish
  ipra_enter [_hi,hz]
  exact lt_zero_absurd _ hz

theorem jet_rescale_mul (q F R S N X T U : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    let D := jetRescale q F R S N X
    Γ ⊢[PRAAx] D (jetMul q F R S N T U) ≐ jetMul q F R S N (D T) (D U) := by
  have e := offset_rescale_mul q F R S N X zero zero T U hq hF hR
    (vanish_below_zero _ _ _ _) (vanish_below_zero _ _ _ _)
  ipra_rw [add_zero,offset_rescale_at_zero,offset_rescale_at_zero,offset_rescale_at_zero] at e
    using [subst_offsetRescale,subst_jetMul]
  exact e

theorem jet_rescale_power (q F R S N X T m : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    Γ ⊢[PRAAx] jetRescale q F R S N X (jetPower q F R S N T m) ≐
      jetPower q F R S N (jetRescale q F R S N X T) m := by
  have e := offset_rescale_power q F R S N X zero T m hq hF hR (vanish_below_zero _ _ _ _)
  ipra_rw [zero_mul,offset_rescale_at_zero,offset_rescale_at_zero] at e
    using [subst_offsetRescale,subst_jetPower]
  exact e

theorem jet_rescale_scale (q F R S N X a T : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hF : Γ ⊢[PRAAx] le one F) :
    Γ ⊢[PRAAx] jetRescale q F R S N X (jetScale q F N a T) ≐
      jetScale q F N a (jetRescale q F R S N X T) := by
  refine sequence_eq_of_entries _ _ _ _ _ ?_
  ipra_enter [hi] with [hq,hF] using [subst_jetRescale,subst_jetScale]
  refine (jet_rescale_at _ _ _ _ _ _ _ _ hi).eqTrans ?_
  refine (mul_pair_congr _ _ _ _ (.eqRefl _) (jet_scale_at _ _ _ _ _ _ hi)).eqTrans ?_
  refine (coeff_scalar_right _ _ _ _ _ _ _ hq hF).eqTrans ?_
  exact (scalar_right_congr _ _ _ (jet_rescale_at _ _ _ _ _ _ _ _ hi).eqSymm).eqTrans
    (jet_scale_at _ _ _ _ _ _ hi).eqSymm

#print axioms jet_rescale_mul
#print axioms jet_rescale_power
#print axioms jet_rescale_scale

end LeanProofs.IPRA.Algebra.FiniteSeries
