import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedLiftFibers

/-! # Average lift multiplicity from the section identity

For each candidate, the equation singles out one correction Z.
Thus summing over Z yields exactly the number of candidates B Q^j,
where B is also the size of the correction interval. -/

set_option autoImplicit false
set_option maxHeartbeats 580000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports
open LeanProofs.IPRA.Combinatorics.PermutationAverage (average hits row_of_fibers)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.FiniteLargestFiber (subst_count)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {p m d t Q j y w : PTm n} {V C R : PTm 2}

theorem lift_row (A : PTm 2) (X : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (h : Γ ⊢[PRAAx] sections V C R p m d t Q j y w) :
    Γ ⊢[PRAAx] ap2 (sumF (rowB (hits (lifts A V C) (move R false)))) (size p m d)
      (pairT X (pairT (pairT j (liftData p m d t Q y)) (pairT j (moveData p m d t w)))) ≐
      size p m d * pw Q j := by
  refine row_of_fibers (trial true A V C) (w := dims p m d t (pairT X (pairT j y))) ?_ ?_
  · ipra_enter [_hi] with [hp] using [subst_dims,subst_size]
    exact trial_lt _ _ _ _ _ _ _ _ _ (le_trans Common.one_le_two hp)
  ipra_enter [hz] with [hp,h] using [subst_count,subst_dims,subst_size,subst_sections,
    subst_moveData,subst_liftData]
  exact lift_fiber _ _ hp h hz

theorem lift_average (A : PTm 2) (hp : Γ ⊢[PRAAx] le two p)
    (h : Γ ⊢[PRAAx] sections V C R p m d t Q j y w) :
    Γ ⊢[PRAAx] average (lifts A V C) (move R false) (size p m t) (size p m d)
      (pw Q j) (pairT j (liftData p m d t Q y)) (pairT j (moveData p m d t w)) := by
  unfold average
  ipra_enter [_hx] with [hp,h] using [subst_size,subst_sections,subst_moveData,subst_liftData]
  exact lift_row A _ hp h

#print axioms lift_average

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
