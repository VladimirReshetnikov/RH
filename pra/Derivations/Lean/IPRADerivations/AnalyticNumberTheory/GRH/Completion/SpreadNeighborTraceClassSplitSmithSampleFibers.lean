import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithZeroMass
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadMassFibers

/-! Sample all ranks from zero through the half-rank, before
identifying isometries. Each sample has a computed class label.
The sizes of those fibers add up to the original sample size. -/

set_option autoImplicit false
set_option maxHeartbeats 330000
set_option maxRecDepth 6500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith

open_ipra exports
open SpreadNeighborSplitChart (halfRank)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open SpreadMassFibers (count subst_count graph count_at column_at partition)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p : PTm n}

def sampleSize (s e : PTm n) := succ (halfRank s e)

def rankTag : PTm 2 :=
  let u := fstT (var 1)
  classIndex (fstT u) (sndT u) (sndT (var 1)) (var 0)

def frequency (s e p i : PTm n) :=
  count rankTag (sampleSize s e) i (data s e p)

def sizes : PTm 2 :=
  let u := fstT (var 1)
  frequency (fstT u) (sndT u) (sndT (var 1)) (var 0)

ipra_subst sampleSize [subst_halfRank]
ipra_subst frequency [subst_count,subst_sampleSize,subst_data]

theorem rankTag_at (s e p k : PTm n) :
    Γ ⊢[PRAAx] inst2 rankTag k (data s e p) ≐ classIndex s e p k := by
  ipra_eval [rankTag,data,subst_classIndex]

theorem sizes_at (s e p i : PTm n) :
    Γ ⊢[PRAAx] inst2 sizes i (data s e p) ≐ frequency s e p i := by
  ipra_eval [sizes,data,subst_frequency]

theorem fiber_cell (s e p k i : PTm n) :
    Γ ⊢[PRAAx] inst2 (colB (graph rankTag)) k (pairT i (data s e p)) ≐
      eqb (classIndex s e p k) i := by
  refine (column_at _ _ _ _).eqTrans ?_
  ipra_rw [rankTag_at]

theorem sizes_sum (s e : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] ap2 (sumF sizes) (classCount s e p) (data s e p) ≐ sampleSize s e := by
  refine .eqTrans ?_ (partition rankTag (sampleSize s e) (classCount s e p) (data s e p) ?_)
  · apply sum_congr_bounded
    ipra_enter [_hi] using [subst_classCount,subst_sampleSize,subst_data]
    exact (sizes_at _ _ _ _).eqTrans (count_at _ _ _ _).eqSymm
  · ipra_enter [hk] with [hp] using [subst_classCount,subst_sampleSize,subst_data,subst_prime]
    exact lt_congr (rankTag_at _ _ _ _).eqSymm (.eqRefl _)
      (class_complete _ _ hp (Common.le_of_lt_succ hk)).andE₁

#print axioms rankTag_at
#print axioms sizes_at
#print axioms fiber_cell
#print axioms sizes_sum

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith
