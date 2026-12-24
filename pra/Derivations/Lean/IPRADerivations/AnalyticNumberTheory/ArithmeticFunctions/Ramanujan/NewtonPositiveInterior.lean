import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.NewtonLeafBounds

/-! # Positivity of each interior term of a Newton row

For a split at j, apply the smaller-degree theorem first to degree j
with the complementary row in the testing vector. Exchange that row
with the elementary factor, so the second application also adds just
one factor to the original testing vector. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 13000

namespace LeanProofs.IPRA.AnalyticNumberTheory.NewtonNormalized

open_ipra
open LeanProofs.IPRA.Algebra.FiniteAlgebra.CyclicRing (cap subst_cap times subst_times coord_swap)
open LeanProofs.IPRA.Analysis.RationalOrderLaws (positive_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)} {N e A k a r j : PTm n}

theorem interior (hn : Γ ⊢[PRAAx] le two N) (hk : Γ ⊢[PRAAx] le k e)
    (h : Γ ⊢[PRAAx] through N k (cap N (bound N e) A (succ r)))
    (ha : Γ ⊢[PRAAx] le a (cap N (bound N e) A r)) (hl : Γ ⊢[PRAAx] leaves N (succ k) a)
    (hj : Γ ⊢[PRAAx] lt j k) (pos : Γ ⊢[PRAAx] le one j) :
    Γ ⊢[PRAAx] test N (times N a (projected N (monus k j))) (projected N j) := by
  have room := times_projected_le_succ ha (le_trans (Common.monus_le_self k j) hk)
  refine through_at h pos (le_of_lt hj) room ?_
  unfold leaves leafRow
  ipra_bind i _hi, s _hs with [hn,hk,h,ha,hl,hj] using [subst_through,subst_cap,subst_bound,
    subst_leaves,subst_test,subst_projected,subst_times,subst_leaf]
  refine .impI ?_
  ipra_branch deg with [hn,hk,h,ha,hl,hj]
  exact positive_congr (coord_swap _ _ _ (c := zero) (le_trans Common.one_le_two hn))
    (complement hn hk h ha hl hj deg)

theorem next_test (hn : Γ ⊢[PRAAx] le two N) (hk : Γ ⊢[PRAAx] le k e)
    (h : Γ ⊢[PRAAx] through N k (cap N (bound N e) A (succ r)))
    (ha : Γ ⊢[PRAAx] le a (cap N (bound N e) A r)) (hl : Γ ⊢[PRAAx] leaves N (succ k) a) :
    Γ ⊢[PRAAx] test N a (projected N (succ k)) := by
  ipra_cases lt_or_le zero k as [pos,low] with [hn,hk,h,ha,hl]
  · have edge := through_at h pos (le_refl k) (times_skew_le_succ ha) (leaves_shift hn hl)
    refine positive_step a hn pos edge ?_
    ipra_enter [hj,hp] with [hn,hk,h,ha,hl] using [subst_through,subst_cap,subst_bound,subst_leaves]
    exact interior hn hk h ha hl hj hp
  · have hz := le_antisymm low (zero_le k)
    ipra_rw [hz] at hl using [subst_leaves]
    ipra_rw [hz] using [subst_test,subst_projected]
    exact leaves_initial hn hl

#print axioms interior
#print axioms next_test

end LeanProofs.IPRA.AnalyticNumberTheory.NewtonNormalized
