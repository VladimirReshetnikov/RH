import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedColumnRead
import IPRADerivations.Foundations.BlockedSum

/-! # Restricting a rectangular map to its first columns

A vector supported in the first `i` coordinates can be multiplied using
just the first `i` columns of the same packed word. -/

set_option autoImplicit false
set_option maxHeartbeats 560000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH (coef_high_zero)
open LeanProofs.IPRA.Foundations.BlockedSum (sum_trim)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p N i u : PTm n}

private theorem vector_at (p m u j : PTm n) :
    Γ ⊢[PRAAx] entry p m u j zero ≐ digit p u j := by
  unfold entry
  ipra_rw [zero_mul,zero_add] using [subst_digit]

theorem dot_short (m M r : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (hi : Γ ⊢[PRAAx] le i N) (hu : Γ ⊢[PRAAx] lt u (pw p i)) :
    Γ ⊢[PRAAx] dot p m N M u r zero ≐ dot p m i M u r zero := by
  unfold dot
  refine (sum_trim _ _ _ _ hi ?_).eqTrans (sum_congr_bounded _ _ _ _ _ ?_)
  · ipra_enter [hj,high] with [hp,hu] using [subst_args]
    exact (factor_at _ _ _ _ _ _ _ _).eqTrans (mul_eq_zero_of_right
      ((vector_at _ _ _ _).eqTrans (coef_high_zero hp hu high)))
  ipra_enter [hj] using [subst_args]
  exact (factor_at _ _ _ _ _ _ _ _).eqTrans ((congrMul (.eqRefl _)
    ((vector_at _ _ _ _).eqTrans (vector_at _ _ _ _).eqSymm)).eqTrans
      (factor_at _ _ _ _ _ _ _ _).eqSymm)

theorem mul_short (m M : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (hi : Γ ⊢[PRAAx] le i N) (hu : Γ ⊢[PRAAx] lt u (pw p i)) :
    Γ ⊢[PRAAx] mul p m N one M u ≐ mul p m i one M u := by
  refine ext hp (mul_lt _ _ _ _ _ hp) (mul_lt _ _ _ _ _ hp) ?_
  unfold agree sameColumn
  ipra_enter [hc,hr] with [hp,hi,hu] using [subst_entry,subst_mul]
  ipra_rw [le_antisymm (Order.le_of_lt_succ hc) (zero_le _)] using [subst_entry]
  exact (mul_at _ _ _ hp hr (le_refl one)).eqTrans
    ((congrAp2 remF (dot_short _ _ _ hp hi hu) (.eqRefl _)).eqTrans
      (mul_at _ _ _ hp hr (le_refl one)).eqSymm)

#print axioms mul_short

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
