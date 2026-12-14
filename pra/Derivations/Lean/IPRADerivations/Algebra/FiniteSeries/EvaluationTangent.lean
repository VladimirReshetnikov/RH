import IPRADerivations.Algebra.FiniteSeries.JetRescale
import IPRADerivations.Algebra.FiniteSeries.OrderPower
import IPRADerivations.Algebra.FiniteSeries.SingleSlot

/-! # Linear coefficients under substitution and rescaling

When Z has zero constant term, only the first power of Z can
contribute to the linear coefficient of a substitution. The power
recursion starts with the unit, so we require its action to fix
the linear coefficient of Z. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

private theorem jet_power_off_tangent (q F R S N Z j : PTm n)
    (hi : Γ ⊢[PRAAx] lt one N) (hz : Γ ⊢[PRAAx] jetVanish q F N Z one)
    (ne : Γ ⊢[PRAAx] neg (one ≐ j)) :
    Γ ⊢[PRAAx] entry (jetPower q F R S N Z j) one ≐ coeffZero q F := by
  ipra_cases (lt_or_le one j) as [late,early] with [hi,hz,ne]
  · exact jet_vanish_at _ _ _ _ _ _ (jet_vanish_power _ _ _ _ _ _ _ _ hz) hi
      (lt_congr (.eqRefl _) (one_mul j).eqSymm late)
  · ipra_cases (zero_or_succ j) as [z,s] with [hi,early,ne]
    · ipra_rw [z,jet_power_zero] using [subst_entry,subst_jetPower]
      exact (sequence_decode constantBody hi).eqTrans (constant_succ _ _ _ zero)
    · exact .botE _ (ne.impE (le_antisymm (Common.one_le_of_pos s) early))

theorem eval_jet_tangent (q F R S d N Z A : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hd : Γ ⊢[PRAAx] le one d)
    (hi : Γ ⊢[PRAAx] lt one N) (hz : Γ ⊢[PRAAx] jetVanish q F N Z one)
    (fix : Γ ⊢[PRAAx] coeffMul q F R S (coeffUnit q F R S) (entry Z one) ≐ entry Z one) :
    Γ ⊢[PRAAx] entry (evalJet q F R S d N Z A) one ≐
      coeffMul q F R S (entry A one) (entry Z one) := by
  refine (jet_sum_at _ _ _ _ _ _ _ hi).eqTrans ?_
  refine (fold_single_slot _ _ _ _ _ one hq (Order.succ_le_succ hd) ?_).eqTrans ?_
  · ipra_enter [_hj,ne] with [hi,hz] using [subst_pairT,subst_taylorData,subst_jetVanish]
    refine (jet_slice_at _ _ _ _).eqTrans ?_
    refine (entry_congr (taylor_body_at _ _ _ _ _ _ _ _ _) (.eqRefl _)).eqTrans ?_
    refine (jet_act_at _ _ _ _ _ _ _ _ hi).eqTrans ?_
    exact (mul_pair_congr _ _ _ _ (.eqRefl _) (jet_power_off_tangent _ _ _ _ _ _ _ hi hz ne)).eqTrans
      (empty_product _ _ _ _ _)
  · refine Prf.eqTrans ?_ (zero_add_product _ _ _ _ _ _ hq)
    refine sum_congr _ _ (.eqRefl _) ((jet_slice_at _ _ _ _).eqTrans ?_)
    refine (entry_congr (taylor_body_at _ _ _ _ _ _ _ _ _) (.eqRefl _)).eqTrans ?_
    refine (jet_act_at _ _ _ _ _ _ _ _ hi).eqTrans (mul_pair_congr _ _ _ _ (jet_entry _ _) ?_)
    refine (entry_congr (jet_power_succ _ _ _ _ _ _ zero) (.eqRefl _)).eqTrans ?_
    ipra_rw [jet_power_zero,jet_const_mul _ _ _ _ _ _ _ hq] using [subst_entry,subst_jetMul]
    exact (jet_act_at _ _ _ _ _ _ _ _ hi).eqTrans fix

theorem jet_rescale_tangent (q F R S N P Z : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hi : Γ ⊢[PRAAx] lt one N)
    (fix : Γ ⊢[PRAAx] coeffMul q F R S (coeffUnit q F R S) (entry Z one) ≐ entry Z one) :
    Γ ⊢[PRAAx] entry (jetRescale q F R S N P Z) one ≐ coeffMul q F R S P (entry Z one) := by
  refine (jet_rescale_at _ _ _ _ _ _ _ _ hi).eqTrans ?_
  refine (mul_pair_congr _ _ _ _ (coeff_power_succ _ _ _ _ _ zero) (.eqRefl _)).eqTrans ?_
  ipra_rw [coeff_power_zero,coeff_mul_comm _ _ _ _ (coeffUnit q F R S) P
    (le_trans Common.one_le_two hq) hF,coeff_mul_assoc _ _ _ _ _ _ _ hq hF hR,fix] using [subst_coeffMul]

#print axioms eval_jet_tangent
#print axioms jet_rescale_tangent

end LeanProofs.IPRA.Algebra.FiniteSeries
