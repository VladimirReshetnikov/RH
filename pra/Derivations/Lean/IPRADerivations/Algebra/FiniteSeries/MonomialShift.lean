import IPRADerivations.Algebra.FiniteSeries.Monomial

/-! # Multiplication by a monomial shifts a finite series -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded)


variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

/-- Extending a coefficient sum past its support leaves it unchanged. -/
theorem fold_extend (f : PTm 2) (q F m t x : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hm : Γ ⊢[PRAAx] le m t)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift t) ⟶ le (Syn.shift m) (var 0) ⟶
      inst2 f (var 0) (Syn.shift x) ≐ coeffZero (Syn.shift q) (Syn.shift F))) :
    Γ ⊢[PRAAx] coeffSum f q F t x ≐ coeffSum f q F m x := by
  refine Prf.impE (φ := le m t) ?_ hm
  ipra_induct_upto t using [subst_coeffSum]
  · ipra_enter [hl]
    ipra_rw [le_antisymm hl (zero_le _)] using [subst_coeffSum]
  · ipra_step [ih,hi] with [hq] using [subst_coeffSum]
    have tail := h.allOpen.wk2.impE hi
    ipra_enter [hl] with [hq,ih,tail]
    ipra_cases (lt_or_eq_of_le hl) as [ltm,e] with [hq,ih,tail]
    · have live := Common.le_of_lt_succ ltm
      refine (coeff_sum_succ _ _ _ _ _).eqTrans ?_
      refine (sum_congr _ _ (ih.impE live) (tail.impE live)).eqTrans ?_
      exact (add_comm_vec _ _ _ _).eqTrans (empty_add_fold _ _ _ _ _ hq)
    · ipra_rw [e] using [subst_coeffSum]

private theorem cross_miss (q F R S N i A B m t : PTm n)
    (ht : Γ ⊢[PRAAx] lt t N) (diff : Γ ⊢[PRAAx] neg (i ≐ t)) :
    Γ ⊢[PRAAx] inst2 (crossBody jetEntry jetEntry) t
      (crossData q F R S (jetMonomial q F N i A) B m) ≐ coeffZero q F := by
  refine (cross_at _ _ _ _ _ _ _ _ _ _).eqTrans ?_
  exact (mul_pair_congr _ _ _ _ ((jet_entry _ _).eqTrans
    (jet_monomial_miss _ _ _ _ _ _ ht diff)) (.eqRefl _)).eqTrans (empty_left_product _ _ _ _ _)

theorem jet_monomial_mul_before (q F R S N i A B m : PTm n)
    (hm : Γ ⊢[PRAAx] lt m N) (hi : Γ ⊢[PRAAx] lt m i) :
    Γ ⊢[PRAAx] entry (jetMul q F R S N (jetMonomial q F N i A) B) m ≐ coeffZero q F := by
  refine (jet_mul_at _ _ _ _ _ _ _ _ hm).eqTrans ?_
  unfold cauchy
  refine fold_zero _ _ _ _ _ ?_
  ipra_enter [ht] with [hm,hi] using [subst_crossData,subst_jetMonomial]
  have tm := Common.le_of_lt_succ ht
  have diff := Common.ne_of_lt (lt_of_le_of_lt tm hi)
  exact cross_miss _ _ _ _ _ _ _ _ _ _ (lt_of_le_of_lt tm hm) (.impI (diff.wk.impE (.eqSymm .hyp0)))

/-- At degree m ≥ i the only nonzero summand can be the one at i. -/
theorem jet_monomial_mul_at (q F R S N i A B m : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hm : Γ ⊢[PRAAx] lt m N) (hi : Γ ⊢[PRAAx] le i m) :
    Γ ⊢[PRAAx] entry (jetMul q F R S N (jetMonomial q F N i A) B) m ≐
      coeffMul q F R S A (entry B (monus m i)) := by
  refine (jet_mul_at _ _ _ _ _ _ _ _ hm).eqTrans ?_
  unfold cauchy
  refine (fold_extend _ _ _ (succ i) _ _ hq (Common.succ_le_succ hi) ?_).eqTrans ?_
  · ipra_enter [ht,late] with [hm] using [subst_crossData,subst_jetMonomial]
    exact cross_miss _ _ _ _ _ _ _ _ _ _ (lt_of_le_of_lt (Common.le_of_lt_succ ht) hm)
      (Common.ne_of_lt late)
  refine (coeff_sum_succ _ _ _ _ _).eqTrans ?_
  refine (sum_congr _ _ (fold_zero _ _ _ _ _ ?_) ?_).eqTrans (zero_add_product _ _ _ _ _ _ hq)
  · ipra_enter [ht] with [hm,hi] using [subst_crossData,subst_jetMonomial]
    have diff := Common.ne_of_lt ht
    exact cross_miss _ _ _ _ _ _ _ _ _ _ (lt_of_le_of_lt (le_trans (le_succ_self _) (lt_of_lt_of_le ht hi)) hm)
      (.impI (diff.wk.impE (.eqSymm .hyp0)))
  · refine (cross_at _ _ _ _ _ _ _ _ _ _).eqTrans ?_
    exact mul_pair_congr _ _ _ _ ((jet_entry _ _).eqTrans
      (jet_monomial_hit _ _ _ _ _ _ (lt_of_le_of_lt hi hm) (.eqRefl _))) (jet_entry _ _)

#print axioms fold_extend
#print axioms jet_monomial_mul_before
#print axioms jet_monomial_mul_at

end LeanProofs.IPRA.Algebra.FiniteSeries
