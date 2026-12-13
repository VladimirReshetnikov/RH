import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithClassAction

/-! Evaluate the action and its inverse on a common parameter tuple.
The inverse switches both the endpoint ranks and the chosen matrices. -/

set_option autoImplicit false
set_option maxHeartbeats 250000
set_option maxRecDepth 6500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith

open_ipra exports
open SpreadNeighborSplitChart (halfRank)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p k q l t m : PTm n}

def moveArgs (s e t m p k q l X Y : PTm n) :=
  pairT (pairT (pairT s e) (pairT q l))
    (pairT (pairT (pairT t m) (pairT p k)) (pairT X Y))

ipra_subst moveArgs

def moveF : PTm 2 :=
  let a := fstT (fstT (var 1))
  let b := fstT (fstT (sndT (var 1)))
  let c := sndT (fstT (sndT (var 1)))
  let d := sndT (fstT (var 1))
  let f := sndT (sndT (var 1))
  move (fstT a) (sndT a) (fstT b) (sndT b) (fstT c) (sndT c) (fstT d) (sndT d)
    (fstT f) (sndT f) (var 0)

def moveG : PTm 2 :=
  let a := fstT (fstT (var 1))
  let b := fstT (fstT (sndT (var 1)))
  let c := sndT (fstT (sndT (var 1)))
  let d := sndT (fstT (var 1))
  let f := sndT (sndT (var 1))
  move (fstT a) (sndT a) (fstT c) (sndT c) (fstT b) (sndT b) (fstT d) (sndT d)
    (sndT f) (fstT f) (var 0)

theorem moveF_at (s e t m p k q l X Y i : PTm n) :
    Γ ⊢[PRAAx] inst2 moveF i (moveArgs s e t m p k q l X Y) ≐
      move s e t m p k q l X Y i := by
  ipra_eval [moveF,moveArgs,subst_move]

theorem moveG_at (s e t m p k q l X Y i : PTm n) :
    Γ ⊢[PRAAx] inst2 moveG i (moveArgs s e t m p k q l X Y) ≐
      move s e p k t m q l Y X i := by
  ipra_eval [moveG,moveArgs,subst_move]

#print axioms moveF_at
#print axioms moveG_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith
