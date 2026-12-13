import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithZeroCount

/-! A numerical mass estimate independent of the primes. The
rank-zero class alone pays at least the reciprocal of the filtered
tower count, both in one list and in any two-list intersection. -/

set_option autoImplicit false
set_option maxHeartbeats 360000
set_option maxRecDepth 6500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith

open_ipra exports
open LeanProofs.IPRA.Analysis
open SpreadNeighborSplitChart (halfRank)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p q : PTm n}

def fiveBox (s e : PTm n) := pw (num 5) (halfRank s e * halfRank s e)
ipra_subst fiveBox [pw,subst_halfRank]

variable (s e : PTm n) (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] prime q)
include hp

theorem zero_weight :
    Γ ⊢[PRAAx] le (common s e p) (rankWeight s e p zero * unitCount s e) :=
  le_congr (rankWeight_exact s e hp (zero_le _)) (.eqRefl _)
    (mul_le_mul_left _ (zero_count s e hp hp))

theorem mass_units : Γ ⊢[PRAAx] le (common s e p) (mass s e p * unitCount s e) :=
  le_trans (zero_weight s e hp) (mul_le_mul_right _ (term_le_sum weights
    (x := data s e p) (class_complete s e hp (zero_le _)).andE₁))

theorem mass_five : Γ ⊢[PRAAx] le (common s e p) (mass s e p * fiveBox s e) :=
  le_trans (mass_units s e hp) (mul_le_mul_left _ (unit_five s e))

include hq

theorem zero_contribution :
    Γ ⊢[PRAAx] le (rankWeight s e p zero * common s e q) (overlap s e p q) := by
  have d := rankMate_of_related s e hp hq (zero_le _) (zero_le _) (zero_related s e hp hq)
  have t := lt_congr d.eqSymm (.eqRefl _) (class_complete s e hq (zero_le _)).andE₁
  exact le_congr (contribution_hit s e t) (.eqRefl _) (term_le_sum (oB crossTable)
    (x := pairT (classCount s e q) (matchData s e p q)) (class_complete s e hp (zero_le _)).andE₁)

theorem overlap_units :
    Γ ⊢[PRAAx] le (common s e p * common s e q) (overlap s e p q * unitCount s e) := by
  refine le_trans (mul_le_mul_right _ (zero_weight s e hp)) ?_
  exact le_congr (by ipra_ring) (.eqRefl _) (mul_le_mul_right _ (zero_contribution s e hp hq))

theorem overlap_five :
    Γ ⊢[PRAAx] le (common s e p * common s e q) (overlap s e p q * fiveBox s e) :=
  le_trans (overlap_units s e hp hq) (mul_le_mul_left _ (unit_five s e))

theorem overlap_positive : Γ ⊢[PRAAx] le one (overlap s e p q) :=
  OrderTactics.one_le_of_mul_left (le_trans
    (Common.one_le_mul _ _ (common_positive s e hp) (common_positive s e hq)) (overlap_units s e hp hq))

#print axioms zero_weight
#print axioms mass_units
#print axioms mass_five
#print axioms zero_contribution
#print axioms overlap_units
#print axioms overlap_five
#print axioms overlap_positive

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith
