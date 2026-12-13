import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithIsometryCount

/-! Isometry classes of the split neighbors. Positivity of the
computed count is an equivalence relation on the permitted ranks,
even when the two primes are different. -/

set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 6500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith

open_ipra exports
open LeanProofs.IPRA.Analysis
open GaussianRationalRightMapRank (rightMap)
open SpreadCodedMatrixAlgebra
open SpreadNeighborSplitChart (halfRank id_integer)
open SpreadNeighborSplitWeak (width)
open SpreadCodedAdaptedNeighbor (integerCells_rightMap)
open SpreadCodedSplitNeighborDeterminant (coded_isometry_trans coded_isometry_refl)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p k q l t m X Y U V : PTm n}

def related (s e p k q l : PTm n) := le one (isoCount s e p k q l)

theorem identity (s e p k : PTm n) :
    let I := matId (width s e)
    Γ ⊢[PRAAx] isometry s e p k p k I I := by
  intro I
  let N := width s e
  have g : Γ ⊢[PRAAx] canonicalCells (form s e p k) N N := rightMap_canonical _ _ _ _ _
  have f : Γ ⊢[PRAAx] canonicalCells (partner s e p k) N N := rightMap_canonical _ _ _ _ _
  have h : Γ ⊢[PRAAx] maps s e p k p k I := .andI (id_integer N)
    (.andI (coded_isometry_refl _ _ g) (coded_isometry_refl _ _ f))
  have z := rightMap_id_left I N N (matId_canonical (Γ := Γ) N)
  exact .andI h (.andI h (.andI z z))

theorem maps_compose (s e : PTm n) (x : Γ ⊢[PRAAx] maps s e p k q l X)
    (y : Γ ⊢[PRAAx] maps s e q l t m Y) :
    let N := width s e
    Γ ⊢[PRAAx] maps s e p k t m (rightMap X Y N N N) :=
  .andI (integerCells_rightMap x.andE₁ y.andE₁)
    (.andI (coded_isometry_trans _ _ _ _ _ _ x.andE₂.andE₁ y.andE₂.andE₁)
      (coded_isometry_trans _ _ _ _ _ _ x.andE₂.andE₂ y.andE₂.andE₂))

theorem iso_compose (s e : PTm n) (x : Γ ⊢[PRAAx] isometry s e p k q l X Y)
    (y : Γ ⊢[PRAAx] isometry s e q l t m U V) :
    let N := width s e
    Γ ⊢[PRAAx] isometry s e p k t m (rightMap X U N N N) (rightMap V Y N N N) :=
  .andI (maps_compose s e x.andE₁ y.andE₁)
    (.andI (maps_compose s e y.andE₂.andE₁ x.andE₂.andE₁)
      (inverse_compose x.andE₁.andE₁ y.andE₂.andE₁.andE₁ x.andE₂.andE₂ y.andE₂.andE₂))

variable (s e : PTm n) (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le k (halfRank s e))
  (hq : Γ ⊢[PRAAx] prime q) (hl : Γ ⊢[PRAAx] le l (halfRank s e))
include hp hk

theorem related_self : Γ ⊢[PRAAx] related s e p k p k :=
  le_trans (Common.one_le_succ _) (iso_complete s e hp hk hp hk (identity s e p k)).andE₁

include hq hl

theorem related_of_isometry (h : Γ ⊢[PRAAx] isometry s e p k q l X Y) :
    Γ ⊢[PRAAx] related s e p k q l :=
  le_trans (Common.one_le_succ _) (iso_complete s e hp hk hq hl h).andE₁

theorem related_symm (h : Γ ⊢[PRAAx] related s e p k q l) :
    Γ ⊢[PRAAx] related s e q l p k := by
  have a := iso_sound s e hp hk hq hl (i := zero) h
  have b := a.andE₂.andE₂
  exact related_of_isometry s e hq hl hp hk
    (.andI a.andE₂.andE₁ (.andI a.andE₁ (.andI b.andE₂ b.andE₁)))

theorem related_trans (ht : Γ ⊢[PRAAx] prime t) (hm : Γ ⊢[PRAAx] le m (halfRank s e))
    (h : Γ ⊢[PRAAx] related s e p k q l) (g : Γ ⊢[PRAAx] related s e q l t m) :
    Γ ⊢[PRAAx] related s e p k t m :=
  related_of_isometry s e hp hk ht hm (iso_compose s e (iso_sound s e hp hk hq hl (i := zero) h)
    (iso_sound s e hq hl ht hm (i := zero) g))

#print axioms identity
#print axioms maps_compose
#print axioms iso_compose
#print axioms related_self
#print axioms related_of_isometry
#print axioms related_symm
#print axioms related_trans

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith
