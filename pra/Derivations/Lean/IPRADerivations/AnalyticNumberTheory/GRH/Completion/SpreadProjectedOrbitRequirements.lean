import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadProjectedOrbitGreedy

/-! The full rational correlation bound and retained near-isometry imply the ramified orbit requirements for the original stack. No restriction is placed on the positive height. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadProjectedOrbit

open_ipra
open LeanProofs.IPRA.Analysis
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open SpreadActionTests (scale)
open SpreadGreedyScalar (translates)
open SpreadGreedyStack (datum fields score rankBody initial)
open SpreadRamifiedBudget (accuracy)
open SpreadRamifiedOrbit (count dimensions requirements at_base)
open SpreadTranslatedArray (funded)
open SpreadTranslatedMoment (limit)
open SpreadAggregateOrbit (raw)
open TerminalJoinNearBound (base farCutoff)
open TerminalLongFormBudget (rankFactor)

variable {Γ : List (Fm PTm 1)}

def checks (S : Inputs) (n t : PTm 1) (T : PTm 3) (a v c z f H x : PTm 1) :=
  let b := base S n t
  let d := count c (succ z) f
  let y := datum a d v (count c z f) x
  let G := succ (fstT y)
  le one v ⋏ le one c ⋏ le f b ⋏ le (pw b (num 9)) (succ z) ⋏ le one H ⋏
    near T G v d y (accuracy b) H ⋏ raw T G v d y (accuracy b) H

theorem orbit (S : Inputs) (n t M : PTm 1) (T : PTm 3) (a v c z f H x : PTm 1)
    (srcF : Γ ⊢[PRAAx] source S.leftModulus S.twist)
    (srcG : Γ ⊢[PRAAx] source S.rightModulus S.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces S t) n)
    (input : Γ ⊢[PRAAx] checks S n t T a v c z f H x) :
    let d := count c (succ z) f
    let y := datum a d v (count c z f) x
    let B := scale T v d y H
    Γ ⊢[PRAAx] requirements S n t M (score T) (rankBody T) (numerator T)
      v c z f (v*B) (v*limit (succ (fstT y)) d (accuracy (base S n t)) B) y := by
  intro d y B
  let m := count c z f
  let b := base S n t
  let K := succ (translates S n t M v m)
  let E := rankFactor (farCutoff S n t) b
  have pack := fields (Γ := Γ) a d v m x
  unfold checks at input
  ipra_rcases input as ⟨hv,hc,hf,level,hh,each,sum⟩
  ipra_rcases dimensions c z f b hc (at_base S n t srcF srcG large) hf level as
    ⟨hd,sub,_,_,_,dim⟩
  have hm := SpreadSelectionDecay.one_le_right_factor (le_trans hd dim)
  have rows := greedy T v d m y (accuracy b) H pack.andE₂.andE₂.andE₁ pack.andE₂.andE₁
    pack.andE₂.andE₂.andE₂ hv hm sub each sum K E
  have hr := funded (Γ := Γ) T (succ (fstT y)) v d y
  have pos := Common.one_le_mul _ _ hv (Common.one_le_mul _ _ (Common.one_le_mul _ _ hr hr) hh)
  exact .andI hv (.andI hc (.andI hf (.andI level (.andI pos
    (.andI (reserve _ _ _ _ _) (.andI (initial T y) rows))))))

#print axioms orbit

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadProjectedOrbit
