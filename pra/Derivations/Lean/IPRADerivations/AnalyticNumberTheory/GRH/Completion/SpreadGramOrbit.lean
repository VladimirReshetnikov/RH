import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadGreedyGram
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadRamifiedOrbitData

/-! The orbit comparison can use the actual Gram table sum and
computed projection program. The same selectors and ranks feed the
two determinant estimates. -/

set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadGramOrbit

open_ipra
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open SpreadGramEntries (Coordinates)
open SpreadGreedyGram (observations numerator rows_of_observations)
open SpreadGreedyScalar (translates)
open SpreadRamifiedBudget (accuracy)
open SpreadRamifiedOrbit (at_base count dimensions requirements)
open TerminalJoinNearBound (base farCutoff)
open TerminalLongFormBudget (rankFactor)

variable {Γ : List (Fm PTm 1)} (S : Inputs) (n t M : PTm 1)
  (X : Coordinates) (q R B p inv : PTm 2) (v c z f H L y : PTm 1)

def moment (B : PTm 2) (d y : PTm 1) :=
  ap2 (sumF B) (d*(succ (fstT y)*d)) y

def checks :=
  let b := base S n t
  let d := count c (succ z) f
  let s := count c z f
  let A := accuracy b
  le one v ⋏ le v L ⋏ le one c ⋏ le f b ⋏ le (pw b (num 9)) (succ z) ⋏
    (fstT (sndT y) ≐ d) ⋏ le one H ⋏
    le (v*moment B d y) (succ (fstT y)*d*d*A*(A+one)*H*H) ⋏ (inst2 R zero y ≐ zero) ⋏
    observations X q R B p inv (succ (translates S n t M v s))
      (rankFactor (farCutoff S n t) b) v d s A H L y

theorem orbit
    (srcF : Γ ⊢[PRAAx] source S.leftModulus S.twist)
    (srcG : Γ ⊢[PRAAx] source S.rightModulus S.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces S t) n)
    (input : Γ ⊢[PRAAx] checks S n t M X q R B p inv v c z f H L y) :
    Γ ⊢[PRAAx] requirements S n t M q R (numerator X R) v c z f H
      (moment B (count c (succ z) f) y) y := by
  unfold checks at input
  ipra_rcases input as ⟨hv,hL,hc,hf,level,width,hH,ref,start,obs⟩
  have hd := (dimensions c z f (base S n t) hc (at_base S n t srcF srcG large) hf level).andE₁
  have rows := rows_of_observations X q R B p inv _ _ _ _ _ _ _ _ _ _
    width hd hv hL (le_refl _) obs
  exact .andI hv (.andI hc (.andI hf (.andI level (.andI hH (.andI ref (.andI start rows))))))

#print axioms orbit

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadGramOrbit
