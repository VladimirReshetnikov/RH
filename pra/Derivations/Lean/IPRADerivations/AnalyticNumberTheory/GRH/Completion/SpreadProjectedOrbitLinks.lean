import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadProjectedOrbitIdentity
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadProjectedOrbitCompression
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadLinkReduction
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadLinkIdentityWeight

/-! The computed maximal fixer and its link comparisons pay the full ambient correlation sum at the two-prime height. Transfer to the retained translates without a stability condition. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadProjectedOrbit

open_ipra
open LeanProofs.IPRA.Analysis
open SpreadLinkReduction (Tables tests two_level)
open SpreadLinkYoung (deviation_test)
open SpreadTranslatedArray (coordinates cost)
open SpreadTranslatedUnitary (action)
open SpreadInducedAction (coisometry)
open SpreadGreedyStack (target)
open SpreadTranslateBundle (image)
open SpreadLevelScale (halfError)
open SpreadRamifiedBudget (accuracy)
open SpreadAggregateOrbit (raw)

variable {n : ℕ} {Γ : List (Fm PTm n)}

structure Links (n : ℕ) where
  data : Tables
  I : PTm n
  z : PTm n
  J : PTm n
  k : PTm n
  m : PTm n
  r : PTm n
  q : PTm n
  u : PTm n

def price (s : Links n) (S : PTm 3) (p : PTm 2) (G M d y b v : PTm n) :=
  tests (coordinates S) s.data p s.I G d y (cost S G M d y)
    s.z s.J b s.k s.m s.r s.q s.u v

theorem ambient_of_links (s : Links n) (S : PTm 3) (p inv U : PTm 2)
    (G M d y b v : PTm n)
    (hg : Γ ⊢[PRAAx] succ (fstT y) ≐ G) (tm : Γ ⊢[PRAAx] target y ≐ M)
    (dy : Γ ⊢[PRAAx] fstT (sndT y) ≐ d)
    (act : Γ ⊢[PRAAx] action S p inv U G M d y)
    (hm : Γ ⊢[PRAAx] le one M) (hd : Γ ⊢[PRAAx] le one d)
    (hv : Γ ⊢[PRAAx] le one v) (hb : Γ ⊢[PRAAx] le (num 9) b)
    (h : Γ ⊢[PRAAx] price s S p G M d y b v) :
    Γ ⊢[PRAAx] ambient S G M d y (accuracy b) (accuracy b) v := by
  have rows := SpreadCompressedMoment.generated S G M d y hg tm dy
  have ref := two_level s.data S p inv U s.I G M d y s.z s.J b s.k s.m s.r s.q s.u v
    hg tm dy act hm hd hv hb h
  exact of_action _ _ _ _ _ _ _ _ _ _ _ _ _ rows act hd hv ref

theorem estimates (s : Links n) (T S : PTm 3) (p inv U : PTm 2) (Q G v M d x y b : PTm n)
    (hc : Γ ⊢[PRAAx] coisometry Q v M)
    (pr : Γ ⊢[PRAAx] image T S Q G v M d x y)
    (hx : Γ ⊢[PRAAx] succ (fstT x) ≐ G) (hy : Γ ⊢[PRAAx] succ (fstT y) ≐ G)
    (tv : Γ ⊢[PRAAx] target x ≐ v) (tm : Γ ⊢[PRAAx] target y ≐ M)
    (dx : Γ ⊢[PRAAx] fstT (sndT x) ≐ d) (dy : Γ ⊢[PRAAx] fstT (sndT y) ≐ d)
    (act : Γ ⊢[PRAAx] action S p inv U G M d y)
    (hm : Γ ⊢[PRAAx] le one M) (hd : Γ ⊢[PRAAx] le one d)
    (hv : Γ ⊢[PRAAx] le one v) (hb : Γ ⊢[PRAAx] le (num 9) b)
    (a : Γ ⊢[PRAAx] deviation_test S M d y b)
    (l : Γ ⊢[PRAAx] discarded S Q G v M d y SpreadLevelScale.discarded)
    (h : Γ ⊢[PRAAx] price s S p G M d y b v) :
    let A := accuracy b
    Γ ⊢[PRAAx] le one A ⋏ near T G v d x A A ⋏ raw T G v d x A A := by
  intro A
  have r := SpreadLevelScale.reserve b (by ipra_le! with [hb])
  have bound := ambient_of_links s S p inv U G M d y b v hy tm dy act hm hd hv hb h
  have loss := losses_of_action S p inv U Q G v M d y A A (halfError b)
    SpreadLevelScale.discarded act a l
  have pos := le_trans (le_trans r.andE₁ (le_add_right _ (halfError b))) (le_add_right _ SpreadLevelScale.discarded)
  exact .andI (le_congr (.eqRefl _) r.andE₂ pos)
    (.andI (all_near _ _ _ _ _ _ _ _ _ _ _ _ _ hc pr r.andE₂.eqSymm r.andE₁ loss)
      (retained T S _ _ _ _ _ _ _ _ _ hc pr hx hy tv tm dx dy hd bound))

#print axioms ambient_of_links
#print axioms estimates

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadProjectedOrbit
