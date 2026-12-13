import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithClassGap

/-! Relate the cross-prime search on the two quotients to
the original isometry test for arbitrary ranks. A covered rank
has a computed representative at the other prime. -/

set_option autoImplicit false
set_option maxHeartbeats 360000
set_option maxRecDepth 6500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith

open_ipra exports
open SpreadNeighborSplitChart (halfRank)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p q t k l : PTm n}

def rankMate (s e p q k : PTm n) := mate s e p q (classIndex s e p k)

def targetRank (s e p q k : PTm n) := classRank s e q (rankMate s e p q k)

ipra_subst rankMate [subst_mate,subst_classIndex]
ipra_subst targetRank [subst_classRank,subst_rankMate]

variable (s e : PTm n) (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] prime q)
include hp

theorem included_self : Γ ⊢[PRAAx] included s e p p := by
  ipra_enter [hi] with [hp] using [subst_prime,subst_classCount,subst_mate]
  have u := related_self _ _ hp (class_kept _ _ hi).andE₁
  exact lt_congr (mate_of_link _ _ hp hp hi hi u).eqSymm (.eqRefl _) hi

include hq

theorem included_trans (ht : Γ ⊢[PRAAx] prime t)
    (h : Γ ⊢[PRAAx] included s e p q) (g : Γ ⊢[PRAAx] included s e q t) :
    Γ ⊢[PRAAx] included s e p t := by
  ipra_enter [hi] with [hp,hq,ht,h,g] using [subst_prime,subst_classCount,subst_mate,subst_included]
  have hj := covered_at _ _ h hi
  have hl := covered_at _ _ g hj
  have u := related_trans _ _ hp (class_kept _ _ hi).andE₁ hq (class_kept _ _ hj).andE₁ ht
    (class_kept _ _ hl).andE₁ (mate_valid _ _ hj) (mate_valid _ _ hl)
  exact lt_congr (mate_of_link _ _ hp ht hi hl u).eqSymm (.eqRefl _) hl

variable (hk : Γ ⊢[PRAAx] le k (halfRank s e))
include hk

theorem target_valid (h : Γ ⊢[PRAAx] lt (rankMate s e p q k) (classCount s e q)) :
    Γ ⊢[PRAAx] le (targetRank s e p q k) (halfRank s e) ⋏
      related s e p k q (targetRank s e p q k) := by
  have a := class_complete s e hp hk
  have b := (class_kept s e a.andE₁).andE₁
  have d := (class_kept s e h).andE₁
  exact .andI d (related_trans s e hp hk hp b hq d
    (related_symm s e hp b hp hk a.andE₂) (mate_valid s e h))

theorem covered_rank (h : Γ ⊢[PRAAx] included s e p q) :
    Γ ⊢[PRAAx] le (targetRank s e p q k) (halfRank s e) ⋏
      related s e p k q (targetRank s e p q k) :=
  target_valid s e hp hq hk (covered_at s e h (class_complete s e hp hk).andE₁)

theorem rankMate_of_related (hl : Γ ⊢[PRAAx] le l (halfRank s e))
    (h : Γ ⊢[PRAAx] related s e p k q l) :
    Γ ⊢[PRAAx] rankMate s e p q k ≐ classIndex s e q l := by
  have a := class_complete s e hp hk
  have b := class_complete s e hq hl
  have d := (class_kept s e a.andE₁).andE₁
  have f := (class_kept s e b.andE₁).andE₁
  exact mate_of_link s e hp hq a.andE₁ b.andE₁
    (related_trans s e hp d hq hl hq f (related_trans s e hp d hp hk hq hl a.andE₂ h)
      (related_symm s e hq f hq hl b.andE₂))

theorem rankMate_criterion (hl : Γ ⊢[PRAAx] le l (halfRank s e)) :
    Γ ⊢[PRAAx] Fm.iff (related s e p k q l) (rankMate s e p q k ≐ classIndex s e q l) := by
  refine .andI (.impI (rankMate_of_related s e hp.wk hq.wk hk.wk hl.wk Prf.hyp0)) (.impI ?_)
  have x : (rankMate s e p q k ≐ classIndex s e q l) :: Γ ⊢[PRAAx]
      rankMate s e p q k ≐ classIndex s e q l := .hyp0
  have b := class_complete s e hq hl
  have d := (class_kept s e b.andE₁).andE₁
  have r := (target_valid s e hp.wk hq.wk hk.wk (lt_congr x.eqSymm (.eqRefl _) b.andE₁.wk)).andE₂
  unfold targetRank at r
  ipra_rw [x] at r using [subst_related,subst_classRank]
  exact related_trans s e hp.wk hk.wk hq.wk d.wk hq.wk hl.wk r b.andE₂.wk

#print axioms included_self
#print axioms included_trans
#print axioms target_valid
#print axioms covered_rank
#print axioms rankMate_of_related
#print axioms rankMate_criterion

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith
