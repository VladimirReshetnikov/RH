import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithPairTest
import IPRADerivations.Foundations.FilteredEnumerationCode

/-! A primitive recursive count of maps preserving both trace forms
between two neighbors. Every index yields a map. Every map has
an index, and the index is unique up to equality of the matrix cells. -/

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 6500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith

open_ipra exports
open LeanProofs.IPRA.Analysis
open GaussianMatrixTransport (subst_transport subst_divideMap)
open LeanProofs.IPRA.Foundations.FilteredEnumerationCode (count_le)
open SpreadMatrixTrace (same subst_same)
open SpreadNeighborSplitChart (halfRank)
open SpreadNeighborSplitWeak (width)
open SpreadCodedTraceFamily (subst_codedRealify)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Foundations.FilteredEnumeration
  (rank sel eqK equalizer_incl equalizer_factor equalizer_unique)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p k q l X i j : PTm n}

def mapCount (s e p k q l : PTm n) :=
  rank (eqK pairTest accepted) (volume (p*q) (halfRank s e)) (arguments s e p k q l)

def mapIndex (s e p k q l X : PTm n) :=
  rank (eqK pairTest accepted) (mapWord s e p k q l X) (arguments s e p k q l)

def keptWord (s e p k q l i : PTm n) :=
  sel (eqK pairTest accepted) i (volume (p*q) (halfRank s e)) (arguments s e p k q l)

def mapAt (s e p k q l i : PTm n) :=
  candidate s e p k q l (keptWord s e p k q l i)

theorem unit_bound (s e : PTm n) :
    Γ ⊢[PRAAx] le (unitCount s e) (capacity two (halfRank s e)) :=
  count_le _ _ _

theorem map_bound (s e p k q l : PTm n) :
    Γ ⊢[PRAAx] le (mapCount s e p k q l) (volume (p*q) (halfRank s e)) :=
  count_le _ _ _

variable (s e : PTm n) (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le k (halfRank s e))
  (hq : Γ ⊢[PRAAx] prime q) (hl : Γ ⊢[PRAAx] le l (halfRank s e))
include hp hk hq hl

theorem map_sound (h : Γ ⊢[PRAAx] lt i (mapCount s e p k q l)) :
    Γ ⊢[PRAAx] maps s e p k q l (mapAt s e p k q l i) :=
  maps_of_admissible s e hp hk hq hl
    (passes_of_test _ _ _ _ _ _ _ (equalizer_incl pairTest accepted h).andE₂)

theorem map_complete (x : Γ ⊢[PRAAx] maps s e p k q l X) :
    let r := mapIndex s e p k q l X
    Γ ⊢[PRAAx] lt r (mapCount s e p k q l) ⋏
      same (mapAt s e p k q l r) X (width s e) (width s e) := by
  dsimp only
  have t := map_word s e hp hk hq hl x
  have u := equalizer_factor pairTest accepted t.andE₁
    (test_of_passes _ _ _ _ _ _ _ t.andE₂.andE₁)
  refine .andI u.andE₁ ?_
  dsimp only [mapAt,keptWord,mapIndex,candidate,restorePair,recover]
  ipra_rw [u.andE₂] using [subst_same,subst_transport,subst_divideMap,subst_codedRealify,
    subst_readA,subst_readB]
  exact t.andE₂.andE₂

theorem map_unique (h : Γ ⊢[PRAAx] lt i (mapCount s e p k q l))
    (g : Γ ⊢[PRAAx] lt j (mapCount s e p k q l))
    (f : Γ ⊢[PRAAx] same (mapAt s e p k q l i) (mapAt s e p k q l j)
      (width s e) (width s e)) : Γ ⊢[PRAAx] i ≐ j := by
  have u := candidate_unique s e hp hk hq hl (equalizer_incl pairTest accepted h).andE₁
    (equalizer_incl pairTest accepted g).andE₁ f
  exact (equalizer_unique pairTest accepted h u).eqTrans
    (equalizer_unique pairTest accepted g (.eqRefl _)).eqSymm

#print axioms unit_bound
#print axioms map_bound
#print axioms map_sound
#print axioms map_complete
#print axioms map_unique

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith
