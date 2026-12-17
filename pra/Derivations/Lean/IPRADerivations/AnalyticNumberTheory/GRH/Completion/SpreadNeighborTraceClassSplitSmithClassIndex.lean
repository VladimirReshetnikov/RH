import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithSubstitution
import IPRADerivations.Foundations.FilteredEnumerationCode

/-! The class index is constant precisely on isometric Smith ranks.
Its value on a retained rank recovers the original index. -/

set_option autoImplicit false
set_option maxHeartbeats 280000
set_option maxRecDepth 6500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith

open_ipra exports
open LeanProofs.IPRA.Foundations.FilteredEnumerationCode (count_le)
open SpreadNeighborSplitChart (halfRank)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Foundations.FilteredEnumeration (rank sel eqK equalizer_unique)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p k l i j : PTm n}

ipra_subst arguments [subst_inbound,subst_outbound,subst_halfRank,subst_residual]
ipra_subst inverseArgs [subst_arguments,subst_halfRank]
ipra_subst mapCount [rank,subst_volume,subst_halfRank,subst_arguments]
ipra_subst rectangle [subst_mapCount]
ipra_subst isoCount [rank,subst_rectangle,subst_inverseArgs]
ipra_subst related [subst_isoCount]
ipra_subst firstRank [Search.mu,subst_halfRank,subst_fixedData]
ipra_subst classData [subst_halfRank,subst_fixedData]
ipra_subst classCount [rank,subst_classData,subst_halfRank]
ipra_subst classRank [sel,Foundations.BoundedReflection.wit,subst_classData,subst_halfRank]
ipra_subst classIndex [rank,subst_firstRank,subst_classData]

theorem class_readback (s e : PTm n) (h : Γ ⊢[PRAAx] lt i (classCount s e p)) :
    Γ ⊢[PRAAx] classIndex s e p (classRank s e p i) ≐ i :=
  (equalizer_unique firstTest (var 0) h (class_kept s e h).andE₂.eqSymm).eqSymm

theorem class_bound (s e p : PTm n) :
    Γ ⊢[PRAAx] le (classCount s e p) (succ (halfRank s e)) :=
  count_le _ _ _

variable (s e : PTm n) (hp : Γ ⊢[PRAAx] prime p)
include hp

theorem classes_positive : Γ ⊢[PRAAx] le one (classCount s e p) :=
  le_trans (Common.one_le_succ _) (class_complete s e hp (zero_le _)).andE₁

theorem class_criterion (hk : Γ ⊢[PRAAx] le k (halfRank s e))
    (hl : Γ ⊢[PRAAx] le l (halfRank s e)) :
    Γ ⊢[PRAAx] Fm.iff (related s e p k p l) (classIndex s e p k ≐ classIndex s e p l) := by
  refine .andI (.impI ?_) (.impI ?_)
  · exact congrAp2 _ (first_invariant s e hp.wk hk.wk hl.wk Prf.hyp0) (.eqRefl _)
  have x := class_complete s e hp hk
  have y := class_complete s e hp hl
  have z := (class_kept s e x.andE₁).andE₁
  have t := related_symm s e hp z hp hk x.andE₂
  have d : (classIndex s e p k ≐ classIndex s e p l) :: Γ ⊢[PRAAx]
      classIndex s e p k ≐ classIndex s e p l := Prf.hyp0
  have g := y.andE₂.wk (ψ := classIndex s e p k ≐ classIndex s e p l)
  ipra_rw [← d] at g using [subst_related,subst_classRank]
  exact related_trans s e hp.wk hk.wk hp.wk z.wk hp.wk hl.wk t.wk g

#print axioms class_readback
#print axioms class_bound
#print axioms classes_positive
#print axioms class_criterion

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith
