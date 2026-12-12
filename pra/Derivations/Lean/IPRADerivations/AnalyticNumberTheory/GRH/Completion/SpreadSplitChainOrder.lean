import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBlockRestriction

/-! The basis count lists the 2r+1 chain coordinates first
and K last. Move K next to the central coordinate to read
the same entries in the strictly upper block model. -/

set_option autoImplicit false
set_option maxHeartbeats 450000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit

open_ipra exports
open SpreadSingular
open LeanProofs.IPRA.Analysis.GaussianRationalPermutationSum
  (contract subst_contract boundedRange inverseLaw subst_boundedRange subst_inverseLaw)
open SpreadKrylov (cut cut_before cut_after subst_cut)
open SpreadDualVolume (upper dimension subst_upper subst_dimension)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def chainLevel (r i : PTm n) := cut i (succ (r+r)) i r

def toBlock (r k i : PTm n) :=
  cut i (succ r) i (cut i (succ (r+r)) (i+k) (monus i r))

def fromBlock (r k i : PTm n) :=
  cut i (succ r) i (cut i (rightStart r k) (i+r) (monus i k))

ipra_subst chainLevel
ipra_subst toBlock
ipra_subst fromBlock

theorem to_block (r k i : PTm n) (hi : Γ ⊢[PRAAx] lt i (dimension r k)) :
    Γ ⊢[PRAAx] lt (toBlock r k i) (dimension r k) ⋏ fromBlock r k (toBlock r k i) ≐ i := by
  unfold toBlock
  ipra_cases (lt_or_le i (succ r)) as [early,late] with [hi]
  · ipra_rw [cut_before _ _ early] using [subst_fromBlock]
    exact .andI hi (cut_before _ _ early)
  ipra_rw [cut_after _ _ late] using [subst_fromBlock]
  ipra_cases (lt_or_le i (succ (r+r))) as [line,extra] with [hi,late]
  · ipra_rw [cut_before _ _ line] using [subst_fromBlock]
    refine .andI (by ipra_le! with [line] using [dimension]) ?_
    unfold fromBlock
    refine (cut_after _ _ ?_).eqTrans ((cut_after _ _ ?_).eqTrans (add_monus _ _))
    · ipra_le! with [late]
    · ipra_le! with [late] using [rightStart]
  · ipra_rw [cut_after _ _ extra] using [subst_fromBlock]
    have e := eq_add_of_le (le_of_lt late)
    refine .andI (by ipra_le! with [hi,e]) ?_
    unfold fromBlock
    refine (cut_after _ _ ?_).eqTrans ((cut_before _ _ ?_).eqTrans ?_)
    · ipra_le! with [extra,e]
    · ipra_le! with [hi,e] using [rightStart,dimension]
    · exact (add_comm _ _).eqTrans e.eqSymm

theorem from_block (r k i : PTm n) (hi : Γ ⊢[PRAAx] lt i (dimension r k)) :
    Γ ⊢[PRAAx] lt (fromBlock r k i) (dimension r k) ⋏ toBlock r k (fromBlock r k i) ≐ i := by
  unfold fromBlock
  ipra_cases (lt_or_le i (succ r)) as [early,late] with [hi]
  · ipra_rw [cut_before _ _ early] using [subst_toBlock]
    exact .andI hi (cut_before _ _ early)
  ipra_rw [cut_after _ _ late] using [subst_toBlock]
  ipra_cases (lt_or_le i (rightStart r k)) as [mid,last] with [hi,late]
  · ipra_rw [cut_before _ _ mid] using [subst_toBlock]
    refine .andI (by ipra_le! with [mid] using [dimension,rightStart]) ?_
    unfold toBlock
    refine (cut_after _ _ ?_).eqTrans ((cut_after _ _ ?_).eqTrans (add_monus _ _))
    · ipra_le! with [late]
    · ipra_le! with [late]
  · ipra_rw [cut_after _ _ last] using [subst_toBlock]
    have e := eq_add_of_le (a := k) (le_trans (b := rightStart r k) (by ipra_le! using [rightStart]) last)
    refine .andI (by ipra_le! with [hi,e]) ?_
    unfold toBlock
    refine (cut_after _ _ ?_).eqTrans ((cut_before _ _ ?_).eqTrans ?_)
    · ipra_le! with [last,e] using [rightStart]
    · ipra_le! with [hi,e] using [dimension]
    · exact (add_comm _ _).eqTrans e.eqSymm

#print axioms to_block
#print axioms from_block

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit
