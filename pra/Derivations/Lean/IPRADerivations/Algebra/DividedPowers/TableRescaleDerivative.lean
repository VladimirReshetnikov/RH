import IPRADerivations.Algebra.DividedPowers.TableDerivative
import IPRADerivations.Algebra.FiniteSeries.JetRescale

/-! # Chain rule for a linear substitution in raw derivative tables

The power at the next index supplies the factor z in the chain
rule. This works at all orders, including multiples of the modulus. -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded)
open Coefficients
open LeanProofs.IPRA.Foundations.SequenceComposition (sequence_eq_of_entries)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem table_diff_rescale (q F R S N z A : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    Γ ⊢[PRAAx] tableDiff N (jetRescale q F R S (succ N) z A) ≐
      jetAct q F R S N z (jetRescale q F R S N z (tableDiff N A)) := by
  refine sequence_eq_of_entries _ _ _ _ _ ?_
  ipra_enter [hi] with [hq,hF,hR] using [subst_tableDiff,subst_jetAct,subst_jetRescale,pw]
  refine (table_diff_at _ _ _ hi).eqTrans
    ((jet_rescale_at _ _ _ _ _ _ _ _ (Common.succ_le_succ hi)).eqTrans ?_)
  refine (mul_pair_congr _ _ _ _ ((coeff_power_succ _ _ _ _ _ _).eqTrans
    (coeff_mul_comm _ _ _ _ _ _ (le_trans Common.one_le_two hq) hF)) (.eqRefl _)).eqTrans ?_
  refine (coeff_mul_assoc _ _ _ _ _ _ _ hq hF hR).eqTrans ?_
  refine Prf.eqTrans ?_ (jet_act_at _ _ _ _ _ _ _ _ hi).eqSymm
  exact mul_pair_congr _ _ _ _ (.eqRefl _) ((jet_rescale_at _ _ _ _ _ _ _ _ hi).eqTrans
    (mul_pair_congr _ _ _ _ (.eqRefl _) (table_diff_at _ _ _ hi))).eqSymm

#print axioms table_diff_rescale

end LeanProofs.IPRA.Algebra.DividedPowers
