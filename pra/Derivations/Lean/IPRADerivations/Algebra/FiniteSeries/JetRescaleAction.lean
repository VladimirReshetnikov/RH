import IPRADerivations.Algebra.FiniteSeries.JetRescaleLinear
import IPRADerivations.Algebra.FiniteSeries.CoefficientPowers

/-! # Rescaling commutes with the action of a coefficient

This includes the action of the unit used for reduction of raw codes. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (sequence_eq_of_entries)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem jet_rescale_act (q F R S N z a A : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    Γ ⊢[PRAAx] jetRescale q F R S N z (jetAct q F R S N a A) ≐
      jetAct q F R S N a (jetRescale q F R S N z A) := by
  refine sequence_eq_of_entries _ _ _ _ _ ?_
  ipra_enter [hi] with [hq,hF,hR] using [subst_jetAct,subst_jetRescale,pw]
  refine (jet_rescale_at _ _ _ _ _ _ _ _ hi).eqTrans (Prf.eqTrans ?_ (jet_act_at _ _ _ _ _ _ _ _ hi).eqSymm)
  refine (mul_pair_congr _ _ _ _ (.eqRefl _) (jet_act_at _ _ _ _ _ _ _ _ hi)).eqTrans ?_
  refine (coeff_mul_assoc _ _ _ _ _ _ _ hq hF hR).eqSymm.eqTrans ?_
  refine (mul_pair_congr _ _ _ _ (coeff_mul_comm _ _ _ _ _ _ (le_trans Common.one_le_two hq) hF)
    (.eqRefl _)).eqTrans ?_
  exact (coeff_mul_assoc _ _ _ _ _ _ _ hq hF hR).eqTrans
    (mul_pair_congr _ _ _ _ (.eqRefl _) (jet_rescale_at _ _ _ _ _ _ _ _ hi).eqSymm)

private theorem add_constants_row (q F a b i : PTm n) :
    let row t := inst2 constantBody i (constantData q F t)
    Γ ⊢[PRAAx] row (coeffAdd q F a b) ≐ coeffAdd q F (row a) (row b) := by
  dsimp only
  ipra_cases (zero_or_succ i) as [h,k]
  · ipra_rw [h,constant_zero,constant_zero,constant_zero] using [subst_coeffAdd,subst_inst2]
  · ipra_rw [k,constant_succ,constant_succ,constant_succ,empty_add_empty] using [subst_coeffAdd,subst_inst2]

theorem jet_const_add (q F N a b : PTm n) :
    Γ ⊢[PRAAx] jetConst q F N (coeffAdd q F a b) ≐ jetAdd q F N (jetConst q F N a) (jetConst q F N b) := by
  refine sequence_eq_of_entries _ _ _ _ _ ?_
  ipra_enter [hi] using [subst_jetConst,subst_coeffAdd,subst_jetAdd]
  refine (sequence_decode constantBody hi).eqTrans (Prf.eqTrans ?_ (jet_add_at _ _ _ _ _ _ hi).eqSymm)
  exact (add_constants_row _ _ _ _ _).eqTrans
    (sum_congr _ _ (sequence_decode constantBody hi).eqSymm (sequence_decode constantBody hi).eqSymm)

#print axioms jet_rescale_act
#print axioms jet_const_add

end LeanProofs.IPRA.Algebra.FiniteSeries
