import IPRADerivations.Algebra.FiniteSeries.PowerPrefix

/-! # Agreement through a given degree under multiplication

If both factors have zero constant term, their coefficients through
degree j also determine the coefficient of the product at j + 1. -/

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (subst_entry)
open LeanProofs.IPRA.Foundations.SequencePrefix (sameThrough subst_sameThrough same_through_at)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem jet_mul_same_through (q F R S N A B C D j : PTm n)
    (hj : Γ ⊢[PRAAx] lt j N)
    (left : Γ ⊢[PRAAx] sameThrough A C j) (right : Γ ⊢[PRAAx] sameThrough B D j) :
    Γ ⊢[PRAAx] sameThrough (jetMul q F R S N A B) (jetMul q F R S N C D) j := by
  unfold sameThrough
  ipra_enter [hi] with [hj,left,right] using [subst_jetMul,subst_sameThrough]
  have live := lt_of_le_of_lt hi hj
  refine (jet_mul_at _ _ _ _ _ _ _ _ live).eqTrans (Prf.eqTrans ?_ (jet_mul_at _ _ _ _ _ _ _ _ live).eqSymm)
  refine fold_congr _ _ _ _ _ _ _ ?_
  ipra_enter [hk] with [hi,left,right] using [subst_crossData,subst_sameThrough]
  refine (convolution_pair_at _ _ _ _ _ _ _ _).eqTrans
    (Prf.eqTrans ?_ (convolution_pair_at _ _ _ _ _ _ _ _).eqSymm)
  exact mul_pair_congr _ _ _ _ (same_through_at left (le_trans (Common.le_of_lt_succ hk) hi))
    (same_through_at right (le_trans (Common.monus_le_self _ _) hi))

theorem jet_mul_next_prefix (q F R S N A B C D j : PTm n)
    (hA : Γ ⊢[PRAAx] jetVanish q F N A one) (hB : Γ ⊢[PRAAx] jetVanish q F N B one)
    (hj : Γ ⊢[PRAAx] lt (succ j) N)
    (left : Γ ⊢[PRAAx] sameThrough A C j) (right : Γ ⊢[PRAAx] sameThrough B D j) :
    Γ ⊢[PRAAx] sameThrough (jetMul q F R S N A B) (jetMul q F R S N C D) (succ j) := by
  have prior := jet_mul_same_through q F R S N A B C D j (le_of_lt hj) left right
  have last := jet_mul_next q F R S N A B C D j hA hB hj left right
  unfold sameThrough
  ipra_enter [hi] with [prior,last] using [subst_sameThrough,subst_entry,subst_jetMul]
  ipra_cases (lt_or_eq_of_le hi) as [early,eq] with [prior,last]
  · exact same_through_at prior (Common.le_of_lt_succ early)
  · ipra_rw [eq] using [subst_entry]
    exact last

#print axioms jet_mul_same_through
#print axioms jet_mul_next_prefix

end LeanProofs.IPRA.Algebra.FiniteSeries
