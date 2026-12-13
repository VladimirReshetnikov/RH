import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadPrefixOrbitTests
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadProjectorOrbit

/-! For the unmodified stack entry program and any payload, the two rational estimates and a translate action imply the ramified orbit requirements. The outer accuracy and selection steps are the original ones. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPrefixOrbit

open_ipra
open LeanProofs.IPRA.Analysis
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open SpreadActionTests (moments scale)
open SpreadGreedyScalar (translates)
open SpreadGreedyStack (datum fields score rankBody initial)
open SpreadProjectorGram (greedy)
open SpreadRamifiedBudget (accuracy)
open SpreadRamifiedOrbit (count dimensions requirements at_base)
open SpreadStackProjector (coefficients estimates_of_tests)
open SpreadTranslatedArray (coordinates)
open SpreadTranslatedTable (reference)
open TerminalJoinNearBound (base farCutoff)
open TerminalLongFormBudget (rankFactor)

variable {Γ : List (Fm PTm 1)}

def numerator (T : PTm 3) :=
  SpreadProjectorGram.numerator (coefficients T) (coordinates T) (SpreadStackProjector.scale T)

def moment (T : PTm 3) (d y : PTm 1) :=
  SpreadGramOrbit.moment (reference (coordinates T)) d y

def checks (S : Inputs) (n t : PTm 1) (T : PTm 3) (p inv U : PTm 2)
    (a v c z f H x : PTm 1) :=
  let b := base S n t
  let d := count c (succ z) f
  let y := datum a d v (count c z f) x
  le one v ⋏ le one c ⋏ le f b ⋏ le (pw b (num 9)) (succ z) ⋏ le one H ⋏
    moments T p inv U v d y (accuracy b) H

theorem orbit (S : Inputs) (n t M : PTm 1) (T : PTm 3) (p inv U : PTm 2)
    (a v c z f H x : PTm 1)
    (srcF : Γ ⊢[PRAAx] source S.leftModulus S.twist)
    (srcG : Γ ⊢[PRAAx] source S.rightModulus S.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces S t) n)
    (h : Γ ⊢[PRAAx] checks S n t T p inv U a v c z f H x) :
    let d := count c (succ z) f
    let y := datum a d v (count c z f) x
    Γ ⊢[PRAAx] requirements S n t M (score T) (rankBody T) (numerator T)
      v c z f (scale T v d y H) (moment T d y) y := by
  intro d y
  let m := count c z f
  let b := base S n t
  let K := succ (translates S n t M v m)
  let E := rankFactor (farCutoff S n t) b
  have pack := fields (Γ := Γ) a d v m x
  have tv := pack.andE₂.andE₂.andE₁
  have td := pack.andE₂.andE₁
  have tm := pack.andE₂.andE₂.andE₂
  unfold checks at h
  ipra_rcases h as ⟨hv,hc,hf,level,hh,act⟩
  ipra_rcases dimensions c z f b hc (at_base S n t srcF srcG large) hf level as
    ⟨hd,sub,_,_,_,dim⟩
  have hm := SpreadSelectionDecay.one_le_right_factor (le_trans hd dim)
  have all := estimates T p inv U v d m y (accuracy b) H tv td tm hv hm sub K E hh act
  have tests := estimates_of_tests (coordinates T) T (reference (coordinates T)) p inv
    K E v d m _ _ y tv tm hv all.andE₂.andE₂
  have rows := greedy _ (coordinates T) _ T (reference (coordinates T)) p inv K E v d m _ _ _ y
    tv td tm hv hd hm (le_refl _) tests
  exact .andI hv (.andI hc (.andI hf (.andI level (.andI all.andE₁
    (.andI all.andE₂.andE₁ (.andI (initial T y) rows))))))

#print axioms orbit

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPrefixOrbit
