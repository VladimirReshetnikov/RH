import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadPivotHistory
import IPRADerivations.Core.SumSplit

/-! The score of a translate counts the free coordinates in its own
block. Pivots and free coordinates partition those s columns. -/

set_option autoImplicit false
set_option maxHeartbeats 360000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPivotExtension

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalPivotHistoryCount (count markedBody zeroBody zeroCount count_partition)
open GaussianRationalRankNullityCriterion (rank finalHistory subst_finalHistory)
open SpreadPivotPrefix (samePrefix)
open SpreadPivotHistory (initial_rank)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def freeCount (B R M s : PTm n) :=
  ap2 (sumF (offB zeroBody)) s (pairT M (finalHistory B R (M+s)))

ipra_subst freeCount

theorem partition (H M s : PTm n) :
    Γ ⊢[PRAAx] le (count H M) (count H (M+s)) ⋏
      (count H (M+s)+ap2 (sumF (offB zeroBody)) s (pairT M H) ≐ count H M+s) := by
  have eq : Γ ⊢[PRAAx] zeroCount H (M+s) ≐
      zeroCount H M+ap2 (sumF (offB zeroBody)) s (pairT M H) :=
    sum_split zeroBody M s H
  refine .andI (le_of_eq_add (sum_split markedBody M s H)) ?_
  have full := count_partition (Γ := Γ) H (M+s)
  have old := count_partition (Γ := Γ) H M
  ipra_lc natEq full - natEq old - natEq eq

theorem extension (A B R M s : PTm n) (cells : Γ ⊢[PRAAx] samePrefix A B R M) :
    Γ ⊢[PRAAx] le (rank A R M) (rank B R (M+s)) ⋏
      (rank B R (M+s)+freeCount B R M s ≐ rank A R M+s) := by
  have result := partition (Γ := Γ) (finalHistory B R (M+s)) M s
  have eq := initial_rank A B R M s cells
  exact .andI (le_congr eq (.eqRefl _) result.andE₁)
    (result.andE₂.eqTrans (congrAdd eq (.eqRefl _)))

#print axioms extension

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPivotExtension
