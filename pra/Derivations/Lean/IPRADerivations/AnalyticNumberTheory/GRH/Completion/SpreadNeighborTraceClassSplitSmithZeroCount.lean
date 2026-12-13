import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithZeroUnits

/-! Count rank-zero isometries using the same residual list for
every pair of primes. Bounded search supplies an inverse only
where the label occurs. -/

set_option autoImplicit false
set_option maxHeartbeats 360000
set_option maxRecDepth 6500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith

open_ipra exports
open LeanProofs.IPRA.Analysis
open SpreadResidueInjection (count_lower)
open SpreadNeighborSplitChart (halfRank)
open SpreadNeighborBox (base)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p q i : PTm n}

def labelF : PTm 2 :=
  let a := fstT (var 1)
  let b := sndT (var 1)
  zeroLabel (fstT a) (sndT a) (fstT b) (sndT b) (var 0)

def labelTest : PTm 2 :=
  monus one (eqb (inst2 labelF (var 0) (sndT (var 1))) (fstT (var 1)))

def labelG : PTm 2 :=
  let a := fstT (var 1)
  let b := sndT (var 1)
  Search.mu labelTest (isoCount (fstT a) (sndT a) (fstT b) zero (sndT b) zero)
    (pairT (var 0) (var 1))

theorem labelF_at (s e p q i : PTm n) :
    Γ ⊢[PRAAx] inst2 labelF i (matchData s e p q) ≐ zeroLabel s e p q i := by
  ipra_eval [labelF,matchData,subst_zeroLabel]

theorem labelG_at (s e p q j : PTm n) :
    Γ ⊢[PRAAx] inst2 labelG j (matchData s e p q) ≐
      Search.mu labelTest (isoCount s e p zero q zero) (pairT j (matchData s e p q)) := by
  ipra_eval [labelG,matchData,Search.mu,subst_isoCount]

theorem label_test (s e p q i j : PTm n) :
    Γ ⊢[PRAAx] inst2 labelTest i (pairT j (matchData s e p q)) ≐
      monus one (eqb (zeroLabel s e p q i) j) := by
  ipra_eval [labelTest,labelF,matchData,subst_eqb,subst_zeroLabel]

variable (s e : PTm n) (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] prime q)
include hp hq

theorem label_cancel (hi : Γ ⊢[PRAAx] lt i (isoCount s e p zero q zero)) :
    Γ ⊢[PRAAx] inst2 labelG (zeroLabel s e p q i) (matchData s e p q) ≐ i := by
  have u := (label_test (Γ := Γ) s e p q i (zeroLabel s e p q i)).eqTrans
    ((congrMonus (.eqRefl _) (eqb_of_eq (.eqRefl _))).eqTrans (monus_self _))
  have b := Search.search_found (f := labelTest) u hi
  have d := Common.eq_of_eqb_compl_zero ((label_test _ _ _ _ _ _).eqSymm.eqTrans b.andE₂.andE₁)
  exact (labelG_at _ _ _ _ _).eqTrans (zero_label_injective s e hp hq b.andE₁ hi d)

theorem zero_count : Γ ⊢[PRAAx] le (isoCount s e p zero q zero) (unitCount s e) := by
  refine le_congr (Common.mul_one_right _) (sum_one_body _ zero)
    (count_lower labelF labelG one _ _ (matchData s e p q) zero one ?_)
  ipra_enter [hi] with [hp,hq] using [subst_prime,subst_matchData,subst_isoCount,subst_unitCount]
  have t := (zero_decode _ _ hp hq hi).andE₁
  refine .andI (lt_congr (labelF_at _ _ _ _ _).eqSymm (.eqRefl _) t)
    (.andI ?_ (by simp [inst2]; exact le_refl _))
  exact (congrInst2 labelG (labelF_at _ _ _ _ _) (.eqRefl _)).eqTrans (label_cancel _ _ hp hq hi)

omit hp hq in
theorem unit_five (s e : PTm n) :
    Γ ⊢[PRAAx] le (unitCount s e) (pw (num 5) (halfRank s e * halfRank s e)) := by
  have r : Γ ⊢[PRAAx] base two ≐ num 5 := by unfold base; ipra_ring
  exact le_congr (.eqRefl _) (congrAp2 _ (.eqRefl _) r) (unit_bound s e)

#print axioms labelF_at
#print axioms labelG_at
#print axioms label_test
#print axioms label_cancel
#print axioms zero_count
#print axioms unit_five

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith
