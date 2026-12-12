import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBlockEntry

/-! Read back both kinds of allowed position. In the first r
rows the inner digit is j+k. For the remaining rows it is i−r.
No digit is assigned inside the central square. -/

set_option autoImplicit false
set_option maxHeartbeats 355000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit

open_ipra exports
open SpreadSingular
open LeanProofs.IPRA.Analysis.GaussianRationalPermutationSum
  (contract subst_contract boundedRange inverseLaw subst_boundedRange subst_inverseLaw)
open SpreadKrylov (cut cut_before cut_after subst_cut)
open SpreadDualVolume (upper dimension subst_upper subst_dimension)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem first_entry (r k i j : PTm n)
    (e : Γ ⊢[PRAAx] lt i j) (hi : Γ ⊢[PRAAx] lt i r) (hj : Γ ⊢[PRAAx] lt j (dimension r k)) :
    Γ ⊢[PRAAx] lt (blockIndex r k i j) (upper r k) ⋏
      blockEntry r k (blockIndex r k i j) ≐ pairT i j := by
  have fit : Γ ⊢[PRAAx] lt (j+k) (width r k) := by ipra_le! with [hj] using [width]
  have high : Γ ⊢[PRAAx] le (succ (k+i)) (j+k) := by ipra_le! with [e]
  ipra_rw [index_first _ _ _ _ e hi,block_size] using [subst_blockEntry]
  refine .andI (Order.mul_add_lt_mul hi fit) ((block_entry _ _ _ _ fit).eqTrans ?_)
  exact (cut_after _ _ high).eqTrans (congrPairT (.eqRefl _) (add_monus _ _))

theorem last_entry (r k i j : PTm n)
    (e : Γ ⊢[PRAAx] lt i j) (hi : Γ ⊢[PRAAx] le r i)
    (first : Γ ⊢[PRAAx] le (rightStart r k) j) (hj : Γ ⊢[PRAAx] lt j (dimension r k)) :
    Γ ⊢[PRAAx] lt (blockIndex r k i j) (upper r k) ⋏
      blockEntry r k (blockIndex r k i j) ≐ pairT i j := by
  have left := eq_add_of_le hi
  have right := eq_add_of_le first
  have ha : Γ ⊢[PRAAx] lt (monus j (rightStart r k)) r := by
    ipra_le! with [right,hj] using [rightStart,dimension]
  have lo : Γ ⊢[PRAAx] lt (monus i r) (succ (k+monus j (rightStart r k))) := by
    ipra_le! with [left,right,e] using [rightStart]
  have hb : Γ ⊢[PRAAx] lt (monus i r) (width r k) := by
    ipra_le! with [ha,lo] using [width,dimension]
  ipra_rw [index_last _ _ _ _ e hi first,block_size] using [subst_blockEntry]
  refine .andI (Order.mul_add_lt_mul ha hb) ((block_entry _ _ _ _ hb).eqTrans ?_)
  exact (cut_before _ _ lo).eqTrans (congrPairT left.eqSymm right.eqSymm)

theorem read_block_index (r k i j : PTm n) (hj : Γ ⊢[PRAAx] lt j (dimension r k))
    (low : Γ ⊢[PRAAx] lt (blockIndex r k i j) (upper r k)) :
    Γ ⊢[PRAAx] blockEntry r k (blockIndex r k i j) ≐ pairT i j := by
  ipra_cases (lt_or_le i j) as [e,below] with [hj,low]
  · ipra_cases (lt_or_le i r) as [first,later] with [e,hj,low]
    · exact (first_entry _ _ _ _ e first hj).andE₂
    · ipra_cases (lt_or_le j (rightStart r k)) as [mid,last] with [e,hj,low,later]
      · exact lt_irrefl _ _ (lt_congr (index_middle _ _ _ _ e later mid) (.eqRefl _) low)
      · exact (last_entry _ _ _ _ e later last hj).andE₂
  · exact lt_irrefl _ _ (lt_congr (index_below _ _ _ _ below) (.eqRefl _) low)

#print axioms first_entry
#print axioms last_entry
#print axioms read_block_index

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit
