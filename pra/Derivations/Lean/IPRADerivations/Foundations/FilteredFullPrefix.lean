import IPRADerivations.Core.SumTactics
import IPRADerivations.Foundations.FilteredRankBound

/-! # Every prefix of a fully retained interval has full rank

A suffix contributes at most its length, so it cannot make up for a
discarded element in the prefix. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.FilteredEnumeration

open_ipra
open BoundedReflection (sgB inst2_sgB)

variable {n : ℕ} {Γ : List (Fm PTm n)} {K : PTm 2} {N i x : PTm n}

theorem rank_prefix_of_full (full : Γ ⊢[PRAAx] rank K N x ≐ N) (hi : Γ ⊢[PRAAx] le i N) :
    Γ ⊢[PRAAx] rank K i x ≐ i := by
  have split := (SumTactics.sum_split_of_le (sgB K) (x := x) hi).eqSymm.eqTrans
    (full.eqTrans (eq_add_of_le hi))
  refine le_antisymm (rank_cap K i x) (le_of_add_le_add_right (c := monus N i)
    (le_congr split (.eqRefl _) (add_le_add_left _ ?_)))
  refine le_congr (.eqRefl _) (Common.mul_one_right _) (sum_le_uniform_bound _ ?_)
  ipra_enter [_hj]
  rw [inst2_offB,inst2_sgB]
  exact Common.sg_le_one _

#print axioms rank_prefix_of_full

end LeanProofs.IPRA.Foundations.FilteredEnumeration
