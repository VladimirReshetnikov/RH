import IPRADerivations.Algebra.DividedPowers.TableProduct
import IPRADerivations.Algebra.FiniteSeries.TableSums
import IPRADerivations.Foundations.SequenceEntries

/-! # Multiplication by the zero table in divided powers -/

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

theorem table_zero_mul (q F R S N A : PTm n) :
    Γ ⊢[PRAAx] tableMul q F R S N (jetZero q F N) A ≐ jetZero q F N := by
  refine sequence_eq_of_entries _ _ _ _ _ ?_
  ipra_enter [hm] using [subst_tableMul,subst_jetZero]
  refine (table_mul_at _ _ _ _ _ _ _ _ hm).eqTrans (Prf.eqTrans ?_ (jet_zero_at _ _ _ _ hm).eqSymm)
  refine fold_zero _ _ _ _ _ ?_
  ipra_enter [hi] with [hm] using [subst_crossData,subst_jetZero]
  have live := lt_of_le_of_lt (Common.le_of_lt_succ hi) hm
  refine (binomial_cross_at _ _ _ _ _ _ _ _ _ _).eqTrans ?_
  refine (scalar_right_congr _ _ _ (mul_pair_congr _ _ _ _
    ((jet_entry _ _).eqTrans (jet_zero_at _ _ _ _ live)) (.eqRefl _))).eqTrans ?_
  exact (scalar_right_congr _ _ _ (empty_left_product _ _ _ _ _)).eqTrans (scalar_zero_vec _ _ _)

#print axioms table_zero_mul

end LeanProofs.IPRA.Algebra.DividedPowers
