import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.SpreadSplitBesselSamples
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.SpreadSplitBlockInverse
import IPRADerivations.Combinatorics.WeightedTests.MatrixTuplePaths

/-! # The free positions of the split block pattern

A free step goes strictly upward from the first r rows or into the
last r columns, or stays within the extra square. These steps form
a transitive relation even when one of the sizes is zero. -/

set_option autoImplicit false
set_option maxHeartbeats 790000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel.Rows

open_ipra
open LeanProofs.IPRA.Foundations.BoundedReflection (one_ne_zero)
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Tuple.Fixed (pattern barrier subst_barrier)
open SpreadDualVolume (upper dimension subst_dimension)
open SpreadKrylov (cut_before cut_after)

variable {n : ℕ} {Γ : List (Fm PTm n)} {r k i j t : PTm n}

def inside (r k i : PTm n) := lt r i ⋏ lt i (rightStart r k)

def step (r k i j : PTm n) :=
  (lt i j ⋏ lt i r) ⋎ (lt i j ⋏ le (rightStart r k) j) ⋎ (inside r k i ⋏ inside r k j)

ipra_subst inside [subst_rightStart]
ipra_subst step [subst_rightStart,subst_inside]

theorem step_trans (u : Γ ⊢[PRAAx] step r k i t) (v : Γ ⊢[PRAAx] step r k t j) :
    Γ ⊢[PRAAx] step r k i j := by
  ipra_cases u as [early,rest] with [v]
  · refine .orI₁ (.andI ?_ early.andE₂)
    ipra_cases v as [a,b] with [early]
    · exact lt_of_lt_of_le early.andE₁ (le_of_lt a.andE₁)
    ipra_cases b as [a,b] with [early]
    · exact lt_of_lt_of_le early.andE₁ (le_of_lt a.andE₁)
    exact lt_of_lt_of_le early.andE₂ (le_of_lt b.andE₂.andE₁)
  ipra_cases rest as [late,mid] with [v]
  · refine .orI₂ (.orI₁ ?_)
    ipra_cases v as [a,b] with [late]
    · exact .andI (lt_of_lt_of_le late.andE₁ (le_of_lt a.andE₁))
        (le_trans late.andE₂ (le_of_lt a.andE₁))
    ipra_cases b as [a,b] with [late]
    · exact .andI (lt_of_lt_of_le late.andE₁ (le_of_lt a.andE₁)) a.andE₂
    exact lt_irrefl _ _ (lt_of_lt_of_le b.andE₁.andE₂ late.andE₂)
  ipra_cases v as [a,b] with [mid]
  · exact lt_irrefl _ _ (lt_of_lt_of_le a.andE₂ (le_of_lt mid.andE₂.andE₁))
  ipra_cases b as [a,b] with [mid]
  · exact .orI₂ (.orI₁ (.andI (lt_of_lt_of_le mid.andE₁.andE₂ a.andE₂) a.andE₂))
  exact .orI₂ (.orI₂ (.andI mid.andE₁ b.andE₂))

theorem step_free (hj : Γ ⊢[PRAAx] lt j (dimension r k))
    (u : Γ ⊢[PRAAx] step r k i j) : Γ ⊢[PRAAx] locked r k i j ≐ zero := by
  ipra_cases u as [early,rest] with [hj]
  · exact free_upper (Common.ne_of_lt (first_entry r k i j early.andE₁ early.andE₂ hj).andE₁)
  ipra_cases rest as [late,mid] with [hj]
  · ipra_cases (lt_or_le i r) as [first,later] with [hj,late]
    · exact free_upper (Common.ne_of_lt (first_entry r k i j late.andE₁ first hj).andE₁)
    exact free_upper (Common.ne_of_lt (last_entry r k i j late.andE₁ later late.andE₂ hj).andE₁)
  exact free_middle mid.andE₁.andE₁ mid.andE₁.andE₂ mid.andE₂.andE₁ mid.andE₂.andE₂

private theorem extra_cases (r k i : PTm n) :
    Γ ⊢[PRAAx] inside r k i ⋎ (extra r k i ≐ zero) := by
  ipra_cases (lt_or_le r i) as [a,b]
  · ipra_cases (lt_or_le i (rightStart r k)) as [c,e] with [a]
    · exact .orI₁ (.andI a c)
    exact .orI₂ (extra_outside (.orI₂ e))
  exact .orI₂ (extra_outside (.orI₁ b))

theorem step_or_locked (r k i j : PTm n) :
    Γ ⊢[PRAAx] step r k i j ⋎ (locked r k i j ≐ one) := by
  ipra_cases (eq_or_ne (blockIndex r k i j) (upper r k)) as [stop,free]
  · ipra_cases (extra_cases r k i) as [a,b] with [stop]
    · ipra_cases (extra_cases r k j) as [c,e] with [stop,a]
      · exact .orI₁ (.orI₂ (.orI₂ (.andI a c)))
      exact .orI₂ (locked_at stop ((congrMul (.eqRefl _) e).eqTrans (mul_zero _)))
    exact .orI₂ (locked_at stop ((congrMul b (.eqRefl _)).eqTrans (zero_mul _)))
  refine .orI₁ ?_
  ipra_cases (lt_or_le i j) as [up,down] with [free]
  · ipra_cases (lt_or_le i r) as [first,later] with [up,free]
    · exact .orI₁ (.andI up first)
    ipra_cases (lt_or_le j (rightStart r k)) as [mid,last] with [up,free,later]
    · exact .botE _ (free.impE (index_middle _ _ _ _ up later mid))
    exact .orI₂ (.orI₁ (.andI up last))
  exact .botE _ (free.impE (index_below _ _ _ _ down))

private theorem path_cases (hj : Γ ⊢[PRAAx] lt j (dimension r k))
    (h : Γ ⊢[PRAAx] locked r k i j ≐ one) (t : PTm n) :
    Γ ⊢[PRAAx] (locked r k i t ≐ one) ⋎ (locked r k t j ≐ one) := by
  ipra_cases (step_or_locked r k i t) as [u,hit] with [h,hj]
  · ipra_cases (step_or_locked r k t j) as [v,hit] with [h,hj,u]
    · exact one_ne_zero _ (h.eqSymm.eqTrans (step_free hj (step_trans u v)))
    exact .orI₂ hit
  exact .orI₁ hit

private theorem mask_entry (i : PTm n) (hj : Γ ⊢[PRAAx] lt j (dimension r k)) :
    Γ ⊢[PRAAx] (inst3 mask i j (pairT r k) ≐ zero) ⋎
      ((inst3 mask i j (pairT r k) ≐ one) ⋏ barrier mask (dimension r k) (pairT r k) i j) := by
  ipra_rw [mask_at]
  ipra_cases (step_or_locked r k i j) as [u,h] with [hj]
  · exact .orI₁ (step_free hj u)
  refine .orI₂ (.andI h ?_)
  unfold barrier
  ipra_enter [_ht] with [h,hj] using [subst_locked,subst_dimension]
  ipra_rw [mask_at,mask_at]
  exact path_cases hj h _

theorem mask_pattern (r k : PTm n) :
    Γ ⊢[PRAAx] pattern mask (dimension r k) (pairT r k) := by
  unfold pattern
  ipra_enter [] using [subst_dimension,subst_barrier]
  ipra_enter [_hi,hj] using [subst_dimension,subst_barrier]
  exact mask_entry _ hj

#print axioms step_trans
#print axioms step_free
#print axioms mask_pattern

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel.Rows
