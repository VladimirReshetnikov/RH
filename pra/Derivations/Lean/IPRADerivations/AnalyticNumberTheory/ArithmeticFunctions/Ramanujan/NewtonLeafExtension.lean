import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.NewtonPositiveInterior

/-! # Extend the Newton tests by one degree

The preceding bound on codes decreases by one iteration. This pays
for the extra multiplication in each smaller-degree test. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 13000

namespace LeanProofs.IPRA.AnalyticNumberTheory.NewtonNormalized

open_ipra
open LeanProofs.IPRA.Algebra.FiniteAlgebra.CyclicRing (cap subst_cap cap_le_succ)

variable {n : ℕ} {Γ : List (Fm PTm n)} {N e A k m a r : PTm n}

private theorem extend_at (hn : Γ ⊢[PRAAx] le two N) (hk : Γ ⊢[PRAAx] lt k e)
    (h : Γ ⊢[PRAAx] through N k (cap N (bound N e) A (succ r)))
    (hm : Γ ⊢[PRAAx] le one m) (lim : Γ ⊢[PRAAx] le m (succ k))
    (ha : Γ ⊢[PRAAx] le a (cap N (bound N e) A r)) (hl : Γ ⊢[PRAAx] leaves N m a) :
    Γ ⊢[PRAAx] test N a (projected N m) := by
  ipra_cases lt_or_le k m as [high,low] with [hn,hk,h,hm,lim,ha,hl]
  · have hit := le_antisymm lim high
    ipra_rw [hit] at hl using [subst_leaves]
    ipra_rw [hit] using [subst_test,subst_projected]
    exact next_test hn (le_of_lt hk) h ha hl
  · exact through_at h hm low (le_trans ha (cap_le_succ _ _ _ _)) hl

theorem through_succ (hn : Γ ⊢[PRAAx] le two N) (hk : Γ ⊢[PRAAx] lt k e)
    (h : Γ ⊢[PRAAx] through N k (cap N (bound N e) A (succ r))) :
    Γ ⊢[PRAAx] through N (succ k) (cap N (bound N e) A r) := by
  unfold through
  ipra_enter [hi,hm] with [hn,hk,h] using [subst_through,subst_cap,subst_bound,subst_probes]
  unfold probes
  ipra_enter [ha,hl] with [hn,hk,h,hi,hm] using [subst_through,subst_cap,subst_bound,
    subst_leaves,subst_test,subst_projected]
  exact extend_at hn hk h hm (Order.le_of_lt_succ hi) (Order.le_of_lt_succ ha) hl

#print axioms through_succ

end LeanProofs.IPRA.AnalyticNumberTheory.NewtonNormalized
