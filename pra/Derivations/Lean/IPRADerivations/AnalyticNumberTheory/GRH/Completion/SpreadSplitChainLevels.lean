import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitChainOrder

/-! Positions of the same level may span the central block.
Strict separation of two levels does imply strict separation
of their positions in different blocks. -/

set_option autoImplicit false
set_option maxHeartbeats 350000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit

open_ipra exports
open SpreadSingular
open LeanProofs.IPRA.Analysis.GaussianRationalPermutationSum
  (contract subst_contract boundedRange inverseLaw subst_boundedRange subst_inverseLaw)
open SpreadKrylov (cut cut_before cut_after subst_cut)
open SpreadDualVolume (upper dimension subst_upper subst_dimension)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem level_bounds (r k i : PTm n) (hi : Γ ⊢[PRAAx] lt i (dimension r k)) :
    Γ ⊢[PRAAx] le (chainLevel r i) (toBlock r k i) ⋏ le (toBlock r k i) (chainLevel r i+k) := by
  unfold chainLevel toBlock
  ipra_cases (lt_or_le i (succ r)) as [early,later] with [hi]
  · have fit := lt_of_lt_of_le early (Order.succ_le_succ (le_add_right r r))
    ipra_rw [cut_before _ _ early,cut_before _ _ fit]
    exact .andI (le_refl _) (le_add_right _ _)
  ipra_rw [cut_after _ _ later]
  ipra_cases (lt_or_le i (succ (r+r))) as [row,extra] with [later,hi]
  · ipra_rw [cut_before _ _ row,cut_before _ _ row]
    exact .andI (le_add_right _ _) (le_refl _)
  · ipra_rw [cut_after _ _ extra,cut_after _ _ extra]
    have e := eq_add_of_le (le_of_lt later)
    exact .andI (by ipra_le! with [extra,e]) (by ipra_le! with [hi,e] using [dimension])

theorem early_position (r k i : PTm n) (h : Γ ⊢[PRAAx] lt (chainLevel r i) r) :
    Γ ⊢[PRAAx] toBlock r k i ≐ chainLevel r i := by
  unfold chainLevel at *
  ipra_cases (lt_or_le i (succ (r+r))) as [row,extra] with [h]
  · ipra_rw [cut_before _ _ row] at h
    exact (cut_before _ _ (by ipra_le! with [h])).eqTrans (cut_before _ _ row).eqSymm
  · ipra_rw [cut_after _ _ extra] at h
    exact lt_irrefl _ _ h

theorem late_position (r k i : PTm n) (h : Γ ⊢[PRAAx] lt r (chainLevel r i)) :
    Γ ⊢[PRAAx] toBlock r k i ≐ chainLevel r i+k := by
  unfold chainLevel at *
  ipra_cases (lt_or_le i (succ (r+r))) as [row,extra] with [h]
  · ipra_rw [cut_before _ _ row] at h
    ipra_rw [cut_before _ _ row]
    exact (cut_after _ _ h).eqTrans (cut_before _ _ row)
  · ipra_rw [cut_after _ _ extra] at h
    exact lt_irrefl _ _ h

theorem lower_positions (r k i j : PTm n) (hi : Γ ⊢[PRAAx] lt i (dimension r k))
    (hj : Γ ⊢[PRAAx] lt j (dimension r k)) (e : Γ ⊢[PRAAx] lt (chainLevel r j) (chainLevel r i)) :
    Γ ⊢[PRAAx] lt (toBlock r k j) (toBlock r k i) ⋏
      (lt (toBlock r k j) r ⋎ le (rightStart r k) (toBlock r k i)) := by
  ipra_cases (lt_or_le (chainLevel r j) r) as [first,mid] with [hi,hj,e]
  · ipra_rw [early_position r k j first]
    exact .andI (lt_of_lt_of_le e (level_bounds r k i hi).andE₁) (.orI₁ first)
  · have high := lt_of_le_of_lt mid e
    ipra_rw [late_position r k i high]
    exact .andI (by ipra_le! with [e,(level_bounds r k j hj).andE₂])
      (.orI₂ (by ipra_le! with [high] using [rightStart]))

#print axioms level_bounds
#print axioms lower_positions

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit
