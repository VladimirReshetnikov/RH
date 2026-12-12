import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticePivotPrice

/-! Minimize a tilted valuation over nonzero entries, replacing zeros by
one specified nonzero entry. The two tilts 0 and 2 give opposite signs. -/

set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeChart

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open LeanProofs.IPRA.Signum (sg)
open Primes (prime)
open RationalPrimeValuation (nonzero value subst_nonzero subst_value)
open RationalSupMetric (numeratorOf)
open TerminalNewtonPrefix (subst_zle)

variable {n : ℕ} {Γ : List (Fm PTm n)}

open RationalIntegerNormalization (normalize)
open RationalArgmin (selected selected_minimal selected_spec rationalLE_congr subst_selected)
open RationalArithmetic (select select_one select_zero)

def tilt (m r i : PTm n) (v : ZT n) :=
  ZT.ofNat (succ m)*v + (ZT.ofNat r - ZT.ofNat one)*ZT.ofNat i

def safe (a : PTm 2) (e x i : PTm n) :=
  select (sg (zabs (numeratorOf (inst2 a i x)))) e i

def key (a : PTm 2) (p m r e x i : PTm n) :=
  let j := safe a e x i
  normalize (tilt m r j (value p (inst2 a j x))) one

def package (p m r e x : PTm n) := pairT (pairT p m) (pairT r (pairT e x))
def keyBody (a : PTm 2) : PTm 2 :=
  let b := fstT (var 1)
  let c := sndT (var 1)
  key a (fstT b) (sndT b) (fstT c) (fstT (sndT c)) (sndT (sndT c)) (var 0)

def pick (a : PTm 2) (p m r e x N : PTm n) :=
  safe a e x (selected (PTm.toPR (keyBody a)) N (package p m r e x))

ipra_subst tilt
ipra_subst safe
ipra_subst key
ipra_subst package
ipra_subst pick [subst_selected]

private theorem key_at (a : PTm 2) (p m r e x i : PTm n) :
    Γ ⊢[PRAAx] RationalArgmin.value (PTm.toPR (keyBody a)) i (package p m r e x) ≐
      key a p m r e x i := by
  refine (toPR_eq (Γ := Γ) (keyBody a) ![i,package p m r e x]).eqTrans ?_
  change Γ ⊢[PRAAx] inst2 (keyBody a) i (package p m r e x) ≐ _
  ipra_eval [keyBody,package]

theorem pick_ok (a : PTm 2) (p m r e x N : PTm n)
    (he : Γ ⊢[PRAAx] le e N) (hn : Γ ⊢[PRAAx] nonzero (inst2 a e x)) :
    let i := pick a p m r e x N
    Γ ⊢[PRAAx] le i N ⋏ nonzero (inst2 a i x) := by
  let i := selected (PTm.toPR (keyBody a)) N (package p m r e x)
  have hi : Γ ⊢[PRAAx] le i N := selected_spec _ _ _
  change Γ ⊢[PRAAx] le (safe a e x i) N ⋏ nonzero (inst2 a (safe a e x i) x)
  ipra_cases (lt_or_le zero (zabs (numeratorOf (inst2 a i x)))) as [u,z] with [he,hn,hi]
  · have f : _ ⊢[PRAAx] safe a e x i ≐ i := select_one _ _ _ (Common.sg_of_one_le u)
    ipra_rw [f]
    exact .andI hi u
  · have f : _ ⊢[PRAAx] safe a e x i ≐ e :=
      select_zero _ _ _ ((Common.congrSg (le_antisymm z (zero_le _))).eqTrans Signum.sg_zero)
    ipra_rw [f]
    exact .andI he hn

theorem pick_min (a : PTm 2) (p m r e x N j : PTm n)
    (hj : Γ ⊢[PRAAx] le j N) (hn : Γ ⊢[PRAAx] nonzero (inst2 a j x)) :
    let i := pick a p m r e x N
    Γ ⊢[PRAAx] zle (tilt m r i (value p (inst2 a i x))) (tilt m r j (value p (inst2 a j x))) := by
  have v := rationalLE_congr (key_at a p m r e x _) (key_at a p m r e x j)
    (selected_minimal (PTm.toPR (keyBody a)) N j (package p m r e x) hj)
  dsimp only [key] at v
  have f : Γ ⊢[PRAAx] safe a e x j ≐ j := select_one _ _ _ (Common.sg_of_one_le hn)
  ipra_rw [f] at v
  have h := TerminalNewtonSecant.compare _ _ one one (le_refl _) (le_refl _) v
  unfold pick
  ipra_zle zsl h

#print axioms pick_ok
#print axioms pick_min

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeChart
