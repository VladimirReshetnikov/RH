import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithClassCross

/-! Both orders of summation compute the same mass of classes
appearing at both primes, with the product denominator. Each
successful match contributes its exact price and each miss zero. -/

set_option autoImplicit false
set_option maxHeartbeats 360000
set_option maxRecDepth 6500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p q i j : PTm n}

def contribution (s e p q i : PTm n) :=
  inst2 (oB crossTable) i (pairT (classCount s e q) (matchData s e p q))

def overlap (s e p q : PTm n) :=
  ap2 (sumF (oB crossTable)) (classCount s e p)
    (pairT (classCount s e q) (matchData s e p q))

ipra_subst contribution [subst_inst2,subst_classCount,subst_matchData]
ipra_subst overlap [subst_classCount,subst_matchData]

theorem contribution_at (s e p q i : PTm n) :
    Γ ⊢[PRAAx] contribution s e p q i ≐
      ap2 (sumF (dB (var 1))) (classCount s e q) (pairT (mate s e p q i) (price s e p q i)) := by
  refine (oB_at _ _ _ _).eqTrans ?_
  apply sum_congr_bounded
  ipra_enter [_hj] using [subst_classCount,subst_matchData,subst_mate,subst_price]
  rw [inst2_dB,show ∀ (u x : PTm (n+1)), inst2 (var 1 : PTm 2) u x = x by simp [inst2]]
  ipra_rw [fst_pair,snd_pair]
  exact row_at _ _ _ _ _ _

theorem contribution_hit (s e : PTm n)
    (h : Γ ⊢[PRAAx] lt (mate s e p q i) (classCount s e q)) :
    Γ ⊢[PRAAx] contribution s e p q i ≐ price s e p q i := by
  have a := sum_delta (var 1) (x := price s e p q i) h
  rw [show ∀ (u x : PTm n), inst2 (var 1 : PTm 2) u x = x by simp [inst2]] at a
  exact (contribution_at _ _ _ _ _).eqTrans a

theorem contribution_miss (s e : PTm n)
    (h : Γ ⊢[PRAAx] le (classCount s e q) (mate s e p q i)) :
    Γ ⊢[PRAAx] contribution s e p q i ≐ zero :=
  (contribution_at _ _ _ _ _).eqTrans (sum_delta_zero _ h)

theorem contribution_le (s e p q i : PTm n) :
    Γ ⊢[PRAAx] le (contribution s e p q i) (price s e p q i) := by
  ipra_cases (lt_or_le (mate s e p q i) (classCount s e q)) as [a,b]
  · exact le_congr (contribution_hit s e a).eqSymm (.eqRefl _) (le_refl _)
  · exact le_congr (contribution_miss s e b).eqSymm (.eqRefl _) (zero_le _)

variable (s e : PTm n) (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] prime q)
include hp hq

theorem contribution_col (hj : Γ ⊢[PRAAx] lt j (classCount s e q)) :
    Γ ⊢[PRAAx] inst2 (pB crossTable) j (pairT (classCount s e p) (matchData s e p q)) ≐
      contribution s e q p j := by
  refine (pB_at _ _ _ _).eqTrans (Prf.eqTrans ?_ (oB_at _ _ _ _).eqSymm)
  apply sum_congr_bounded
  ipra_enter [hi] with [hp,hq,hj] using [subst_prime,subst_classCount,subst_matchData]
  exact (col_at _ _ _ _ _ _).eqTrans ((cross_swap _ _ hp hq hi hj).eqTrans
    (row_at _ _ _ _ _ _).eqSymm)

theorem overlap_balance : Γ ⊢[PRAAx] overlap s e p q ≐ overlap s e q p := by
  refine (fubini crossTable _ _ _).eqTrans ?_
  apply sum_congr_bounded
  ipra_enter [hj] with [hp,hq] using [subst_prime,subst_classCount,subst_matchData]
  exact contribution_col _ _ hp hq hj

#print axioms contribution_at
#print axioms contribution_hit
#print axioms contribution_miss
#print axioms contribution_le
#print axioms contribution_col
#print axioms overlap_balance

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith
