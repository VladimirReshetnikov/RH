import IPRADerivations.Algebra.FiniteSeries.JetRescale
import IPRADerivations.Algebra.FiniteSeries.PrimeScalar
import IPRADerivations.Algebra.FiniteSeries.ScaleProduct
import IPRADerivations.Algebra.FiniteSeries.ScaledConvolution
import IPRADerivations.Algebra.FiniteSeries.ScaledEntrySum

/-! # Natural dilation commutes with univariate substitution

On diagonal m, the factors p^i and p^(m−i) multiply to p^m. Thus
dilating the output of a substitution is equivalent to dilating its
argument, even when p is a zero divisor. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_eq_of_entries)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem jet_dilation_mul (q F R S N p A B : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hF : Γ ⊢[PRAAx] le one F) :
    let D := jetDilation q F N p
    Γ ⊢[PRAAx] D (jetMul q F R S N A B) ≐ jetMul q F R S N (D A) (D B) := by
  dsimp only
  refine sequence_eq_of_entries _ _ _ _ _ ?_
  ipra_enter [hm] with [hq,hF] using [subst_jetDilation,subst_jetMul]
  refine (jet_dilation_at _ _ _ _ _ _ hm).eqTrans ?_
  refine (scalar_right_congr _ _ _ (jet_mul_at _ _ _ _ _ _ _ _ hm)).eqTrans ?_
  refine Prf.eqTrans ?_ (jet_mul_at _ _ _ _ _ _ _ _ hm).eqSymm
  refine fold_scale _ _ _ _ _ _ _ _ hq ?_
  ipra_enter [hi] with [hq,hF,hm] using [subst_crossData,subst_jetDilation,pw]
  have l := lt_of_le_of_lt (Common.le_of_lt_succ hi) hm
  have r := lt_of_le_of_lt (Common.monus_le_self _ (var 0)) hm
  refine (scalar_right_congr _ _ _ (convolution_pair_at _ _ _ _ _ _ _ _)).eqTrans ?_
  refine Prf.eqTrans ?_ (convolution_pair_at _ _ _ _ _ _ _ _).eqSymm
  unfold convolutionPair
  refine Prf.eqTrans ?_ (mul_pair_congr _ _ _ _ (jet_dilation_at _ _ _ _ _ _ l)
    (jet_dilation_at _ _ _ _ _ _ r)).eqSymm
  refine Prf.eqTrans ?_ (coeff_scale_product _ _ _ _ _ _ _ _ hq hF).eqSymm
  have split := eq_add_of_le (Common.le_of_lt_succ hi)
  ipra_rw [(congrAp2 powF split (.eqRefl _)).eqTrans (pw_add _ _ _)] using [subst_coeffScale]

theorem jet_dilation_unit (q F R S N p : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    Γ ⊢[PRAAx] jetDilation q F N p (jetUnit q F R S N) ≐ jetUnit q F R S N := by
  refine sequence_eq_of_entries _ _ _ _ _ ?_
  ipra_enter [hi] with [hq,hF,hR] using [subst_jetDilation,subst_jetUnit,pw]
  refine (jet_dilation_at _ _ _ _ _ _ hi).eqTrans ?_
  unfold jetUnit jetConst
  refine (scalar_right_congr _ _ _ (sequence_decode constantBody hi)).eqTrans ?_
  refine Prf.eqTrans ?_ (sequence_decode constantBody hi).eqSymm
  ipra_cases (zero_or_succ (var 0)) as [z,s] with [hq,hF,hR]
  · ipra_rw [z,constant_zero,pw_zero] using [subst_coeffScale,subst_inst2,pw]
    exact coeff_unit_one _ _ _ _ hq hF hR
  · ipra_rw [s,constant_succ] using [subst_coeffScale,subst_inst2,pw]
    exact scalar_zero_vec _ _ _

theorem jet_dilation_power (q F R S N p A m : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    Γ ⊢[PRAAx] jetDilation q F N p (jetPower q F R S N A m) ≐
      jetPower q F R S N (jetDilation q F N p A) m := by
  ipra_induct m using [subst_jetDilation,subst_jetPower]
  · ipra_rw [jet_power_zero,jet_power_zero] using [subst_jetDilation]
    exact jet_dilation_unit _ _ _ _ _ _ hq hF hR
  · ipra_step [ih] with [hq,hF] using [subst_jetDilation,subst_jetPower]
    ipra_rw [jet_power_succ,jet_power_succ] using [subst_jetDilation]
    exact (jet_dilation_mul _ _ _ _ _ _ _ _ (le_trans Common.one_le_two hq) hF).eqTrans
      (jet_mul_congr _ _ _ _ _ ih (.eqRefl _))

theorem jet_dilation_eval (q F R S d N p Z E : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    Γ ⊢[PRAAx] jetDilation q F N p (evalJet q F R S d N Z E) ≐
      evalJet q F R S d N (jetDilation q F N p Z) E := by
  refine sequence_eq_of_entries _ _ _ _ _ ?_
  ipra_enter [hi] with [hq,hF,hR] using [subst_jetDilation,subst_evalJet,pw]
  refine (jet_dilation_at _ _ _ _ _ _ hi).eqTrans ?_
  refine .eqSymm (scaled_entry_sum _ _ _ _ _ _ _ _ _ _ (le_trans Common.one_le_two hq) hi ?_)
  ipra_enter [hj] with [hq,hF,hR,hi] using [subst_jetDilation,subst_taylorData,pw]
  ipra_rw [taylor_body_at,taylor_body_at] using [subst_entry,subst_coeffScale]
  refine (jet_act_at _ _ _ _ _ _ _ _ hi).eqTrans ?_
  refine Prf.eqTrans ?_ (scalar_right_congr _ _ _ (jet_act_at _ _ _ _ _ _ _ _ hi)).eqSymm
  refine Prf.eqTrans ?_ (coeff_scalar_right _ _ _ _ _ _ _ (le_trans Common.one_le_two hq) hF)
  refine mul_pair_congr _ _ _ _ (.eqRefl _) (Prf.eqTrans ?_ (jet_dilation_at _ _ _ _ _ _ hi))
  exact entry_congr (jet_dilation_power _ _ _ _ _ _ _ _ hq hF hR).eqSymm (.eqRefl _)

#print axioms jet_dilation_mul
#print axioms jet_dilation_unit
#print axioms jet_dilation_power
#print axioms jet_dilation_eval

end LeanProofs.IPRA.Algebra.FiniteSeries
