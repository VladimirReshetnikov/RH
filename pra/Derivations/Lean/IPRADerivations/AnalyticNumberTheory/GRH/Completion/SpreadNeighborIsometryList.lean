import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborIsometrySearch
import IPRADerivations.Foundations.FilteredEnumeration

/-! All integral isometries between two finite trace tables.
The list has a tested inverse for each entry. A Gram certificate
at both ends suffices for coverage. Two entries agreeing as maps
on the given rectangle have the same index. -/

set_option autoImplicit false
set_option maxHeartbeats 360000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborIsometryList

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.FilteredEnumeration (rank sel eqK equalizer_incl equalizer_unique equalizer_factor)
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open SpreadNeighborIsometrySearch (test data subst_data witness found included)
open SpreadNeighborLattice (isometry inverse subst_inverse)
open SpreadNeighborInverseBound (normalize normalize_isometry inverse_bound restored normalized)
open SpreadNeighborCodeBound (bound subst_bound)
open SpreadNeighborTraceForm (pull subst_pull restores)
open SpreadNeighborFiniteGroup (Frames metric first)
open SpreadNeighborGramFrame (product)
open SpreadNeighborCancellation (equal subst_equal)
open SpreadMatrixTrace (chain subst_same)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def size (T : PTm 2) (M N C t u : PTm n) :=
  rank (eqK (test T) zero) (succ (bound N C)) (data M N C t u)
def element (T : PTm 2) (M N C t u r : PTm n) :=
  sel (eqK (test T) zero) r (succ (bound N C)) (data M N C t u)
def position (T : PTm 2) (M N C t u X : PTm n) :=
  rank (eqK (test T) zero) X (data M N C t u)

ipra_subst size [rank,subst_bound,subst_data]
ipra_subst element [sel,Foundations.BoundedReflection.wit,subst_bound,subst_data]
ipra_subst position [rank,subst_data]

variable {T : PTm 2} {F : Frames} {M N C t u r s L x G K X Y : PTm n}

theorem selected (hr : Γ ⊢[PRAAx] lt r (size T M N C t u)) :
    let X := element T M N C t u r
    let Y := witness T M N C t u X
    Γ ⊢[PRAAx] (normalize Y X N ≐ X) ⋏ isometry T M N t u X Y := by
  have e := (equalizer_incl (test T) zero hr).andE₂
  simp only [inst2,PTm.subst_zero] at e
  exact found e

theorem unique (hr : Γ ⊢[PRAAx] lt r (size T M N C t u))
    (hs : Γ ⊢[PRAAx] lt s (size T M N C t u))
    (e : Γ ⊢[PRAAx] equal (element T M N C t u r) (element T M N C t u s) N N) :
    Γ ⊢[PRAAx] r ≐ s := by
  have a := (selected hr).andE₁
  have b := (selected hs).andE₁
  ipra_rw [a.eqSymm,b.eqSymm] at e using [subst_equal]
  have g := a.eqSymm.eqTrans ((SpreadNeighborProductCode.recoded e).eqTrans b)
  exact (equalizer_unique (test T) zero hr g).eqTrans
    (equalizer_unique (test T) zero hs (.eqRefl _)).eqSymm

theorem member (hm : Γ ⊢[PRAAx] lt zero M)
    (a : Γ ⊢[PRAAx] metric F T L N C s x) (b : Γ ⊢[PRAAx] metric F T L N C t x)
    (h : Γ ⊢[PRAAx] isometry T M N (pairT s x) (pairT t x) (rightMap G K N N N) Y) :
    let X := rightMap G K N N N
    let r := position T M N C (pairT s x) (pairT t x) X
    Γ ⊢[PRAAx] lt r (size T M N C (pairT s x) (pairT t x)) ⋏
      element T M N C (pairT s x) (pairT t x) r ≐ X := by
  intro X r
  have g := first hm h.andE₂.andE₂.andE₂
  have small := product G K b.andE₂ g a.andE₁ h.andE₁
  have inv := inverse_bound b.andE₂ b.andE₁ a.andE₂ h.andE₂.andE₂.andE₁ h.andE₂.andE₁ g
  refine equalizer_factor (test T) zero (Common.succ_le_succ small) ?_
  simpa only [inst2,PTm.subst_zero] using included (normalize_isometry h) inv

theorem forward (h : Γ ⊢[PRAAx] isometry T M N t u X Y) :
    Γ ⊢[PRAAx] isometry T M N t u (normalize Y X N) Y := by
  ipra_obtain ⟨a,b,c,d⟩ := h
  have e : Γ ⊢[PRAAx] inverse Y X N := .andI c.andE₂ c.andE₁
  have g := restored e
  refine .andI (normalized e a) (.andI b (.andI (.andI g.andE₂ g.andE₁) ?_))
  have q := c.andE₂
  ipra_enter [hj] with [q,d] using [subst_rightMap,Analysis.GaussianRationalRightInverseRank.subst_identityCells,
    SpreadNeighborLattice.subst_preserves,subst_pull,subst_same,SpreadNeighborInverseBound.subst_normalize]
  refine chain (restores q _ _) ?_
  ipra_elim d at (var 0) with [hj] using [subst_same,subst_pull]

theorem coverage (hm : Γ ⊢[PRAAx] lt zero M)
    (a : Γ ⊢[PRAAx] metric F T L N C s x) (b : Γ ⊢[PRAAx] metric F T L N C t x)
    (h : Γ ⊢[PRAAx] isometry T M N (pairT s x) (pairT t x) X Y) :
    let Q := normalize Y X N
    let r := position T M N C (pairT s x) (pairT t x) Q
    Γ ⊢[PRAAx] lt r (size T M N C (pairT s x) (pairT t x)) ⋏
      element T M N C (pairT s x) (pairT t x) r ≐ Q :=
  member hm a b (forward h)

#print axioms selected
#print axioms unique
#print axioms coverage

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborIsometryList
