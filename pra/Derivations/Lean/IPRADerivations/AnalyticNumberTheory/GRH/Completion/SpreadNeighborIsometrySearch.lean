import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborIsometryCheck

/-! The inverse is found by bounded search, so a single forward
code contributes at most one entry of the isometry list. -/

set_option autoImplicit false
set_option maxHeartbeats 240000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborIsometrySearch

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalRightMapRank (rightMap)
open SpreadNeighborIsometryCheck (check subst_check passing of_product)
open SpreadNeighborCodeBound (bound subst_bound)
open SpreadNeighborLattice (isometry)
open SpreadNeighborInverseBound (normalize)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def trial (T : PTm 2) : PTm 2 :=
  let w := var 1
  check T (fstT w) (fstT (sndT w)) (fstT (sndT (sndT w)))
    (fstT (sndT (sndT (sndT w)))) (sndT (sndT (sndT (sndT w)))) (var 0)

def payload (M N t u X : PTm n) := pairT M (pairT N (pairT t (pairT u X)))
def witness (T : PTm 2) (M N C t u X : PTm n) :=
  Search.mu (trial T) (succ (bound N C)) (payload M N t u X)

def data (M N C t u : PTm n) := pairT M (pairT N (pairT C (pairT t u)))
def cost (T : PTm 2) (M N C t u X : PTm n) :=
  monus (succ (witness T M N C t u X)) (succ (bound N C))

def test (T : PTm 2) : PTm 2 :=
  let w := var 1
  cost T (fstT w) (fstT (sndT w)) (fstT (sndT (sndT w)))
    (fstT (sndT (sndT (sndT w)))) (sndT (sndT (sndT (sndT w)))) (var 0)

ipra_subst payload
ipra_subst witness [Search.mu,subst_bound,subst_payload]
ipra_subst data
ipra_subst cost [subst_witness,subst_bound]

theorem trial_at (T : PTm 2) (M N t u X Y : PTm n) :
    Γ ⊢[PRAAx] inst2 (trial T) Y (payload M N t u X) ≐ check T M N t u X Y := by
  ipra_eval [trial,payload,subst_check]

theorem test_at (T : PTm 2) (M N C t u X : PTm n) :
    Γ ⊢[PRAAx] inst2 (test T) X (data M N C t u) ≐ cost T M N C t u X := by
  ipra_eval [test,data,subst_cost]

variable {T : PTm 2} {M N C t u X Y G K : PTm n}

theorem found (h : Γ ⊢[PRAAx] inst2 (test T) X (data M N C t u) ≐ zero) :
    let Y := witness T M N C t u X
    Γ ⊢[PRAAx] (normalize Y X N ≐ X) ⋏ isometry T M N t u X Y := by
  intro Y
  have b : Γ ⊢[PRAAx] lt Y (succ (bound N C)) := (test_at _ _ _ _ _ _ _).eqSymm.eqTrans h
  have a := (Search.search_spec (Γ := Γ) (f := trial T) (succ (bound N C)) zero
    (payload M N t u X)).andE₂.andE₁.impE b
  exact passing ((trial_at _ _ _ _ _ _ _).eqSymm.eqTrans a)

theorem included (h : Γ ⊢[PRAAx] isometry T M N t u (rightMap G K N N N) Y)
    (b : Γ ⊢[PRAAx] le Y (bound N C)) :
    Γ ⊢[PRAAx] inst2 (test T) (rightMap G K N N N) (data M N C t u) ≐ zero := by
  have r := (trial_at _ _ _ _ _ _ _).eqTrans (of_product h)
  exact (test_at _ _ _ _ _ _ _).eqTrans
    (Search.search_found (f := trial T) r (Common.succ_le_succ b)).andE₁

#print axioms found
#print axioms included

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborIsometrySearch
