import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadAggregateOrbitGreedy

/-! An alternative orbit certificate on the actual prefix stack. Its numerical tests are the normalized deviation of each translate and one rational second moment over all pairs. The allowance uses integer division after clearing denominators. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadAggregateOrbit

open_ipra
open LeanProofs.IPRA.Analysis
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open SpreadActionTests (scale)
open SpreadGreedyScalar (translates)
open SpreadGreedyStack (datum fields score rankBody initial)
open SpreadPrefixOrbit (numerator)
open SpreadRamifiedBudget (accuracy)
open SpreadRamifiedOrbit (count dimensions requirements at_base)
open SpreadTranslatedArray (funded)
open TerminalJoinNearBound (base farCutoff)
open TerminalLongFormBudget (rankFactor)

variable {Γ : List (Fm PTm 1)}

def checks (S : Inputs) (n t : PTm 1) (T : PTm 3) (a v c z f h x : PTm 1) :=
  let b := base S n t
  let d := count c (succ z) f
  let y := datum a d v (count c z f) x
  let G := succ (fstT y)
  le one v ⋏ le one c ⋏ le f b ⋏ le (pw b (num 9)) (succ z) ⋏ le one (h+h) ⋏
    blocks T G v d y (accuracy b) (h+h) ⋏ budget T G v d y (accuracy b) (h+h)

theorem orbit (S : Inputs) (n t M : PTm 1) (T : PTm 3) (a v c z f h x : PTm 1)
    (srcF : Γ ⊢[PRAAx] source S.leftModulus S.twist)
    (srcG : Γ ⊢[PRAAx] source S.rightModulus S.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces S t) n)
    (input : Γ ⊢[PRAAx] checks S n t T a v c z f h x) :
    let d := count c (succ z) f
    let y := datum a d v (count c z f) x
    Γ ⊢[PRAAx] requirements S n t M (score T) (rankBody T) (numerator T)
      v c z f (scale T v d y (h+h)) (allowance T (succ (fstT y)) v d y (accuracy (base S n t)) (h+h)) y := by
  intro d y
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
  have rows := greedy T v d m y (accuracy b) h pack.andE₂.andE₂.andE₁ pack.andE₂.andE₁
    pack.andE₂.andE₂.andE₂ hv hm sub hh K E each sum
  have hr := funded (Γ := Γ) T (succ (fstT y)) v d y
  have pos := Common.one_le_mul _ _ (Common.one_le_mul _ _ hr hr) hh
  exact .andI hv (.andI hc (.andI hf (.andI level (.andI pos
    (.andI (Division.mul_quo_le (Common.pos_of_one_le hv)) (.andI (initial T y) rows))))))

#print axioms orbit

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadAggregateOrbit
