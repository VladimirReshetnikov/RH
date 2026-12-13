import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithClassReversal

/-! A bounded search transports a class to its mate at another
prime, returning the target list size on a miss. Where a mate
exists this search is a partial bijection. -/

set_option autoImplicit false
set_option maxHeartbeats 350000
set_option maxRecDepth 6500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p q i j : PTm n}

def link (s e p q i j : PTm n) := related s e p (classRank s e p i) q (classRank s e q j)

def matchData (s e p q : PTm n) := pairT (pairT s e) (pairT p q)

def matchTest : PTm 2 :=
  let x := sndT (var 1)
  let s := fstT (fstT x)
  let e := sndT (fstT x)
  let p := fstT (sndT x)
  let q := sndT (sndT x)
  monus one (isoCount s e p (classRank s e p (fstT (var 1))) q (classRank s e q (var 0)))

def mate (s e p q i : PTm n) :=
  Search.mu matchTest (classCount s e q) (pairT i (matchData s e p q))

ipra_subst link [subst_related,subst_classRank]
ipra_subst matchData
ipra_subst mate [Search.mu,subst_classCount,subst_matchData]

theorem match_at (s e p q i j : PTm n) :
    Γ ⊢[PRAAx] inst2 matchTest j (pairT i (matchData s e p q)) ≐
      monus one (isoCount s e p (classRank s e p i) q (classRank s e q j)) := by
  ipra_eval [matchTest,matchData,subst_isoCount,subst_classRank]

theorem mate_valid (s e : PTm n) (h : Γ ⊢[PRAAx] lt (mate s e p q i) (classCount s e q)) :
    Γ ⊢[PRAAx] link s e p q i (mate s e p q i) := by
  have g := Search.search_spec (Γ := Γ) (f := matchTest) (classCount s e q) zero
    (pairT i (matchData s e p q))
  exact (match_at _ _ _ _ _ _).eqSymm.eqTrans (g.andE₂.andE₁.impE h)

variable (s e : PTm n) (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] prime q)
  (hi : Γ ⊢[PRAAx] lt i (classCount s e p))
include hp hq hi

theorem link_reverse (hj : Γ ⊢[PRAAx] lt j (classCount s e q))
    (h : Γ ⊢[PRAAx] link s e p q i j) : Γ ⊢[PRAAx] link s e q p j i :=
  related_symm s e hp (class_kept s e hi).andE₁ hq (class_kept s e hj).andE₁ h

theorem mate_of_link (hj : Γ ⊢[PRAAx] lt j (classCount s e q))
    (h : Γ ⊢[PRAAx] link s e p q i j) : Γ ⊢[PRAAx] mate s e p q i ≐ j := by
  have a := (Search.search_found (f := matchTest) ((match_at s e p q i j).eqTrans h) hj).andE₁
  have u := link_reverse s e hp hq hi a (mate_valid s e a)
  exact class_unique s e hq a hj (related_trans s e hq (class_kept s e a).andE₁ hp
    (class_kept s e hi).andE₁ hq (class_kept s e hj).andE₁ u h)

theorem mate_cancel (h : Γ ⊢[PRAAx] lt (mate s e p q i) (classCount s e q)) :
    Γ ⊢[PRAAx] mate s e q p (mate s e p q i) ≐ i :=
  mate_of_link s e hq hp h hi (link_reverse s e hp hq hi h (mate_valid s e h))

theorem mate_weight (h : Γ ⊢[PRAAx] lt (mate s e p q i) (classCount s e q)) :
    Γ ⊢[PRAAx] inst2 weights i (data s e p) * common s e q ≐
      inst2 weights (mate s e p q i) (data s e q) * common s e p := by
  have a : Γ ⊢[PRAAx] orderAt s e p i ≐ orderAt s e q (mate s e p q i) :=
    same_order s e hp (class_kept s e hi).andE₁ hq (class_kept s e h).andE₁ (mate_valid s e h)
  ipra_rw [← weight_exact s e hp hi,← weight_exact s e hq h,a]
  ipra_ring

#print axioms match_at
#print axioms mate_valid
#print axioms link_reverse
#print axioms mate_of_link
#print axioms mate_cancel
#print axioms mate_weight

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith
