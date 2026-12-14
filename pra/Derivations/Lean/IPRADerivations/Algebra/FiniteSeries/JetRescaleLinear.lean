import IPRADerivations.Algebra.FiniteSeries.JetRescale
import IPRADerivations.Algebra.FiniteSeries.Constants
import IPRADerivations.Foundations.SequenceEntries

/-! # Rescaling a jet preserves addition and fixes reduced constants -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (sequence_eq_of_entries)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem jet_rescale_congr (q F R S N : PTm n) {z w A B : PTm n}
    (hz : Γ ⊢[PRAAx] z ≐ w) (h : Γ ⊢[PRAAx] A ≐ B) :
    Γ ⊢[PRAAx] jetRescale q F R S N z A ≐ jetRescale q F R S N w B := by
  ipra_rw [hz,h] using [subst_jetRescale]

theorem jet_rescale_initial_zero (q F R S N z A : PTm n)
    (h : Γ ⊢[PRAAx] entry A zero ≐ coeffZero q F) :
    Γ ⊢[PRAAx] entry (jetRescale q F R S (succ N) z A) zero ≐ coeffZero q F :=
  (jet_rescale_at _ _ _ _ _ _ _ zero (Common.one_le_succ N)).eqTrans
    ((mul_pair_congr _ _ _ _ (.eqRefl _) h).eqTrans (empty_product _ _ _ _ _))

theorem jet_rescale_zero (q F R S N z : PTm n) :
    Γ ⊢[PRAAx] jetRescale q F R S N z (jetZero q F N) ≐ jetZero q F N := by
  refine sequence_eq_of_entries _ _ _ _ _ ?_
  ipra_enter [hi] using [subst_jetRescale,subst_jetZero]
  refine (jet_rescale_at _ _ _ _ _ _ _ _ hi).eqTrans (Prf.eqTrans ?_ (jet_zero_at _ _ _ _ hi).eqSymm)
  exact (mul_pair_congr _ _ _ _ (.eqRefl _) (jet_zero_at _ _ _ _ hi)).eqTrans (empty_product _ _ _ _ _)

theorem jet_rescale_add (q F R S N z A B : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] jetRescale q F R S N z (jetAdd q F N A B) ≐
      jetAdd q F N (jetRescale q F R S N z A) (jetRescale q F R S N z B) := by
  refine sequence_eq_of_entries _ _ _ _ _ ?_
  ipra_enter [hi] with [hq] using [subst_jetRescale,subst_jetAdd]
  refine (jet_rescale_at _ _ _ _ _ _ _ _ hi).eqTrans (Prf.eqTrans ?_ (jet_add_at _ _ _ _ _ _ hi).eqSymm)
  refine (mul_pair_congr _ _ _ _ (.eqRefl _) (jet_add_at _ _ _ _ _ _ hi)).eqTrans ?_
  exact (mul_add_vec _ _ _ _ _ _ _ hq).eqTrans (sum_congr _ _
    (jet_rescale_at _ _ _ _ _ _ _ _ hi).eqSymm (jet_rescale_at _ _ _ _ _ _ _ _ hi).eqSymm)

private theorem rescale_constant_row (q F R S z a i : PTm n) :
    let x := inst2 constantBody i (constantData q F a)
    Γ ⊢[PRAAx] coeffMul q F R S (coeffPower q F R S z i) x ≐
      coeffMul q F R S (coeffUnit q F R S) x := by
  dsimp only
  ipra_cases (zero_or_succ i) as [h,k]
  · ipra_rw [h,coeff_power_zero] using [subst_coeffMul,subst_inst2,subst_coeffPower]
  · ipra_rw [k,constant_succ,empty_product,empty_product] using [subst_coeffMul,subst_inst2,subst_coeffPower]

theorem jet_rescale_const (q F R S N z a : PTm n) :
    Γ ⊢[PRAAx] jetRescale q F R S N z (jetConst q F N a) ≐
      jetAct q F R S N (coeffUnit q F R S) (jetConst q F N a) := by
  refine sequence_eq_of_entries _ _ _ _ _ ?_
  ipra_enter [hi] using [subst_jetRescale,subst_jetConst,subst_jetAct,subst_coeffUnit]
  refine (jet_rescale_at _ _ _ _ _ _ _ _ hi).eqTrans (Prf.eqTrans ?_ (jet_act_at _ _ _ _ _ _ _ _ hi).eqSymm)
  refine (mul_pair_congr _ _ _ _ (.eqRefl _) (sequence_decode constantBody hi)).eqTrans ?_
  exact (rescale_constant_row _ _ _ _ _ _ _).eqTrans
    (mul_pair_congr _ _ _ _ (.eqRefl _) (sequence_decode constantBody hi).eqSymm)

#print axioms jet_rescale_congr
#print axioms jet_rescale_initial_zero
#print axioms jet_rescale_zero
#print axioms jet_rescale_add
#print axioms jet_rescale_const

end LeanProofs.IPRA.Algebra.FiniteSeries
