import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadProjectorGreedy
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadStackOrbit
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadRestrictedTranslate

/-! Greedy selection on translates restricted to the tensor basis.
The projector uses the original target coordinates. Its common
denominator can change at each step of the selection. -/

set_option autoImplicit false
set_option maxHeartbeats 700000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadProjectorOrbit

open_ipra
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open SpreadGramEntries (Coordinates)
open SpreadProjectorGram (Projector numerator estimates greedy)
open SpreadRestrictedTranslate (input params restricted)
open SpreadGreedyScalar (translates)
open SpreadGreedyStack (fields score rankBody initial)
open SpreadGramOrbit (moment)
open SpreadRamifiedBudget (accuracy)
open SpreadRamifiedOrbit (at_base count dimensions requirements)
open TerminalJoinNearBound (base farCutoff)
open TerminalLongFormBudget (rankFactor)

variable {Γ : List (Fm PTm 1)} (S : Inputs) (n t M : PTm 1)
  (P : Projector) (X : Coordinates) (D : PTm 2) (T : PTm 3) (B p inv : PTm 2) (a v c z f H u : PTm 1)

def checks :=
  let b := base S n t
  let d := count c (succ z) f
  let s := count c z f
  let y := input a v c z f u
  let A := accuracy b
  le one v ⋏ le one c ⋏ le f b ⋏ le (pw b (num 9)) (succ z) ⋏ le one H ⋏
    le (v*moment B d y) (succ a*d*d*A*(A+one)*H*H) ⋏
    estimates P X D (restricted T) B p inv (succ (translates S n t M v s))
      (rankFactor (farCutoff S n t) b) v d A H y

theorem orbit
    (srcF : Γ ⊢[PRAAx] source S.leftModulus S.twist)
    (srcG : Γ ⊢[PRAAx] source S.rightModulus S.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces S t) n)
    (h : Γ ⊢[PRAAx] checks S n t M P X D T B p inv a v c z f H u) :
    let d := count c (succ z) f
    let y := input a v c z f u
    let U := restricted T
    Γ ⊢[PRAAx] requirements S n t M (score U) (rankBody U) (numerator P X D)
      v c z f H (moment B d y) y := by
  intro d y U
  have pack := fields (Γ := Γ) a d v (count c z f) (params c z f u)
  unfold checks at h
  ipra_rcases h as ⟨hv,hc,hf,level,hH,ref,obs⟩
  ipra_rcases dimensions c z f (base S n t) hc (at_base S n t srcF srcG large) hf level as
    ⟨hd,_,_,_,_,dim⟩
  have hs := SpreadSelectionDecay.one_le_right_factor (le_trans hd dim)
  refine .andI hv (.andI hc (.andI hf (.andI level (.andI hH
    (.andI ?_ (.andI (initial U y) ?_))))))
  · ipra_rw [pack.andE₁]
    exact ref
  · exact greedy P X D U B p inv _ _ _ _ _ _ _ _ y pack.andE₂.andE₂.andE₁
      pack.andE₂.andE₁ pack.andE₂.andE₂.andE₂ hv hd hs (le_refl _) obs

#print axioms orbit

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadProjectorOrbit
