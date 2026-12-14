import IPRADerivations.Algebra.DividedPowers.Readers
import IPRADerivations.Algebra.DividedPowers.TableProduct
import IPRADerivations.Algebra.FiniteSeries.ZeroSeries

/-! # Differentiate a finite divided-power table

A derivative with N rows reads rows 1 through N of its input.
In the product rule the intermediate product may have any length M
of at least N + 1. Each differentiated factor needs only N rows. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (sequence_eq_of_entries)
open Coefficients

variable {n : ℕ} {Γ : List (Fm PTm n)}

def tableDiff (N A : PTm n) := sequence (derivative jetEntry) N A
ipra_subst tableDiff [subst_sequence]

theorem table_diff_at (N A i : PTm n) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] entry (tableDiff N A) i ≐ entry A (succ i) :=
  (sequence_decode _ hi).eqTrans ((derivative_at _ _ _).eqTrans (jet_entry _ _))

private theorem diff_read (N A i : PTm n) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] Fm.all (le (var 0) (Syn.shift i) ⟶
      inst2 jetEntry (succ (var 0)) (Syn.shift A) ≐ inst2 jetEntry (var 0) (Syn.shift (tableDiff N A))) := by
  ipra_enter [hj] with [hi] using [subst_tableDiff]
  exact (jet_entry _ _).eqTrans ((jet_entry _ _).eqTrans (table_diff_at _ _ _ (lt_of_le_of_lt hj hi))).eqSymm

variable [Coefficients]

theorem table_diff_mul (q F R S N M A B : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hl : Γ ⊢[PRAAx] le (succ N) M) :
    Γ ⊢[PRAAx] tableDiff N (tableMul q F R S M A B) ≐
      jetAdd q F N (tableMul q F R S N (tableDiff N A) B) (tableMul q F R S N A (tableDiff N B)) := by
  refine sequence_eq_of_entries _ _ _ _ _ ?_
  ipra_enter [hi] with [hq,hl] using [subst_tableDiff,subst_tableMul,subst_jetAdd]
  have live := le_trans (Common.succ_le_succ hi) hl
  refine (table_diff_at _ _ _ hi).eqTrans ((table_mul_at _ _ _ _ _ _ _ _ live).eqTrans ?_)
  refine Prf.eqTrans ?_ ((jet_add_at _ _ _ _ _ _ hi).eqTrans
    (sum_congr _ _ (table_mul_at _ _ _ _ _ _ _ _ hi) (table_mul_at _ _ _ _ _ _ _ _ hi))).eqSymm
  exact binomial_leibniz _ _ _ _ _ _ _ _ _ _ _ _ _ hq (diff_read _ _ _ hi) (diff_read _ _ _ hi)

theorem table_diff_add (q F N M A B : PTm n) (hl : Γ ⊢[PRAAx] le (succ N) M) :
    Γ ⊢[PRAAx] tableDiff N (jetAdd q F M A B) ≐ jetAdd q F N (tableDiff N A) (tableDiff N B) := by
  refine sequence_eq_of_entries _ _ _ _ _ ?_
  ipra_enter [hi] with [hl] using [subst_tableDiff,subst_jetAdd]
  have live := le_trans (Common.succ_le_succ hi) hl
  refine (table_diff_at _ _ _ hi).eqTrans ((jet_add_at _ _ _ _ _ _ live).eqTrans ?_)
  exact ((jet_add_at _ _ _ _ _ _ hi).eqTrans
    (sum_congr _ _ (table_diff_at _ _ _ hi) (table_diff_at _ _ _ hi))).eqSymm

theorem table_diff_scale (q F N M a A : PTm n) (hl : Γ ⊢[PRAAx] le (succ N) M) :
    Γ ⊢[PRAAx] tableDiff N (jetScale q F M a A) ≐ jetScale q F N a (tableDiff N A) := by
  refine sequence_eq_of_entries _ _ _ _ _ ?_
  ipra_enter [hi] with [hl] using [subst_tableDiff,subst_jetScale]
  have live := le_trans (Common.succ_le_succ hi) hl
  refine (table_diff_at _ _ _ hi).eqTrans ((jet_scale_at _ _ _ _ _ _ live).eqTrans ?_)
  exact ((jet_scale_at _ _ _ _ _ _ hi).eqTrans (scalar_right_congr _ _ _ (table_diff_at _ _ _ hi))).eqSymm

theorem table_diff_const (q F N M a : PTm n) (hl : Γ ⊢[PRAAx] le (succ N) M) :
    Γ ⊢[PRAAx] tableDiff N (jetConst q F M a) ≐ jetZero q F N := by
  refine sequence_eq_of_entries _ _ _ _ _ ?_
  ipra_enter [hi] with [hl] using [subst_tableDiff,subst_jetConst,subst_jetZero]
  have live := le_trans (Common.succ_le_succ hi) hl
  refine (table_diff_at _ _ _ hi).eqTrans ((sequence_decode constantBody live).eqTrans ?_)
  exact (constant_succ _ _ _ _).eqTrans (jet_zero_at _ _ _ _ hi).eqSymm

#print axioms subst_tableDiff
#print axioms table_diff_at
#print axioms table_diff_mul
#print axioms table_diff_add
#print axioms table_diff_scale
#print axioms table_diff_const

end LeanProofs.IPRA.Algebra.DividedPowers
