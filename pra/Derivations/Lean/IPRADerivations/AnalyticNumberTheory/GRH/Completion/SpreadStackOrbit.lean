import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadGramOrbit
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadGreedyStack

/-! Feed the actual stacked translate matrices to the ramified
comparison, eliminating all separate rank and count observations. -/

set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadStackOrbit

open_ipra
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open SpreadGramEntries (Coordinates)
open SpreadGreedyGram (numerator)
open SpreadGreedyScalar (translates)
open SpreadGreedyStack (datum fields score rankBody estimates observed initial)
open SpreadGramOrbit (moment)
open SpreadRamifiedBudget (accuracy)
open SpreadRamifiedOrbit (at_base count dimensions requirements)
open TerminalJoinNearBound (base farCutoff)
open TerminalLongFormBudget (rankFactor)

variable {Γ : List (Fm PTm 1)} (S : Inputs) (n t M : PTm 1)
  (X : Coordinates) (T : PTm 3) (B p inv : PTm 2) (a v c z f H L u : PTm 1)

def checks :=
  let b := base S n t
  let d := count c (succ z) f
  let s := count c z f
  let y := datum a d v s u
  let A := accuracy b
  le one v ⋏ le v L ⋏ le one c ⋏ le f b ⋏ le (pw b (num 9)) (succ z) ⋏ le one H ⋏
    le (v*moment B d y) (succ a*d*d*A*(A+one)*H*H) ⋏
    estimates X T B p inv (succ (translates S n t M v s))
      (rankFactor (farCutoff S n t) b) v d A H L y

theorem orbit
    (srcF : Γ ⊢[PRAAx] source S.leftModulus S.twist)
    (srcG : Γ ⊢[PRAAx] source S.rightModulus S.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces S t) n)
    (input : Γ ⊢[PRAAx] checks S n t M X T B p inv a v c z f H L u) :
    let d := count c (succ z) f
    let y := datum a d v (count c z f) u
    Γ ⊢[PRAAx] requirements S n t M (score T) (rankBody T) (numerator X (rankBody T))
      v c z f H (moment B d y) y := by
  intro d y
  have pack := fields (Γ := Γ) a d v (count c z f) u
  unfold checks at input
  ipra_rcases input as ⟨hv,hL,hc,hf,level,hH,ref,obs⟩
  ipra_rcases dimensions c z f (base S n t) hc (at_base S n t srcF srcG large) hf level as
    ⟨hd,_,_,_,_,dim⟩
  have hs := SpreadSelectionDecay.one_le_right_factor (le_trans hd dim)
  have rows := observed X T B p inv _ _ _ _ _ _ _ _ y pack.andE₂.andE₂.andE₁
    pack.andE₂.andE₂.andE₂ hs obs
  apply SpreadGramOrbit.orbit S n t M X _ _ B p inv v c z f H L y srcF srcG large
  refine .andI hv (.andI hL (.andI hc (.andI hf (.andI level (.andI pack.andE₂.andE₁
    (.andI hH (.andI ?_ (.andI (initial T y) rows))))))))
  ipra_rw [pack.andE₁]
  exact ref

#print axioms orbit

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadStackOrbit
