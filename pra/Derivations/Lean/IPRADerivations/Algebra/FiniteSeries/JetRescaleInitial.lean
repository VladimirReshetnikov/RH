import IPRADerivations.Algebra.FiniteSeries.EvaluationTwist
import IPRADerivations.Algebra.FiniteSeries.ConstantCoefficient
import IPRADerivations.Algebra.FiniteSeries.Indeterminate
import IPRADerivations.Algebra.FiniteSeries.CoefficientPowers

/-! # Constant terms and normalization under rescaling and twisting

A constant term equal to one is preserved by both operations. The
resulting jets absorb multiplication by the unit for every input Y,
since rescaling multiplies each entry by a coefficient power.
-/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (sequence_eq_of_entries)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem jet_rescale_initial (q F R S d z Y : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (init : Γ ⊢[PRAAx] entry Y zero ≐ coeffUnit q F R S) :
    Γ ⊢[PRAAx] entry (jetRescale q F R S (succ d) z Y) zero ≐ coeffUnit q F R S :=
  (jet_rescale_at _ _ _ _ _ _ _ zero (Common.one_le_succ d)).eqTrans
    ((mul_pair_congr _ _ _ _ (coeff_power_zero _ _ _ _ _) init).eqTrans (unit_square _ _ _ _ hq hF hR))

theorem jet_twist_initial (q F R S d z t Y : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (init : Γ ⊢[PRAAx] entry Y zero ≐ coeffUnit q F R S) :
    Γ ⊢[PRAAx] entry (jetTwist q F R S (succ d) z t Y) zero ≐ coeffUnit q F R S := by
  refine (jet_power_at_zero _ _ _ _ _ _ _ (le_trans Common.one_le_two hq) (Common.one_le_succ d)).eqTrans ?_
  exact (coeff_power_congr _ _ _ _ (jet_rescale_initial _ _ _ _ _ _ _ hq hF hR init) (.eqRefl _)).eqTrans
    (coeff_unit_power _ _ _ _ _ hq hF hR)

theorem jet_rescale_fixed (q F R S N z Y : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    let A := jetRescale q F R S N z Y
    Γ ⊢[PRAAx] jetMul q F R S N A (jetUnit q F R S N) ≐ A := by
  have pos := le_trans Common.one_le_two hq
  refine (jet_mul_comm _ _ _ _ _ _ _ pos hF).eqTrans ((jet_const_mul _ _ _ _ _ _ _ pos).eqTrans ?_)
  refine sequence_eq_of_entries _ _ _ _ _ ?_
  ipra_enter [hi] with [hq,hF,hR] using [subst_jetAct,subst_jetRescale,subst_coeffUnit,pw]
  refine (jet_act_at _ _ _ _ _ _ _ _ hi).eqTrans ?_
  refine (mul_pair_congr _ _ _ _ (.eqRefl _) (jet_rescale_at _ _ _ _ _ _ _ _ hi)).eqTrans ?_
  refine (coeff_mul_assoc _ _ _ _ _ _ _ hq hF hR).eqSymm.eqTrans ?_
  exact (mul_pair_congr _ _ _ _ (coeff_power_unit _ _ _ _ _ _ hq hF hR) (.eqRefl _)).eqTrans
    (jet_rescale_at _ _ _ _ _ _ _ _ hi).eqSymm

theorem jet_twist_fixed (q F R S N z t Y : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    let A := jetTwist q F R S N z t Y
    Γ ⊢[PRAAx] jetMul q F R S N A (jetUnit q F R S N) ≐ A :=
  (jet_mul_comm _ _ _ _ _ _ _ (le_trans Common.one_le_two hq) hF).eqTrans
    (jet_power_unit _ _ _ _ _ _ _ hq hF hR)

#print axioms jet_rescale_initial
#print axioms jet_twist_initial
#print axioms jet_rescale_fixed
#print axioms jet_twist_fixed

end LeanProofs.IPRA.Algebra.FiniteSeries
