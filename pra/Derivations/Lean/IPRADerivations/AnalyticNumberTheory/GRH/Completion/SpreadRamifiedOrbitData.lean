import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadRamifiedOrbit
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadGreedyScalar

/-! Instantiate the two source dimensions in the greedy comparison.
Each of the c blocks contains a grid of side z+1. The coordinates
for the ramified columns range over the grid of side z. The rank
and moment premises refer to these specific column counts. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedOrbit

open_ipra
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open SpreadGreedyScalar (translates data)
open SpreadGreedySequence (rows)
open SpreadRamifiedBudget (accuracy)
open TerminalJoinNearBound (base farCutoff)
open TerminalLongFormBudget (rankFactor)

variable {Γ : List (Fm PTm 1)} (S : Inputs) (n t M : PTm 1) (q R P : PTm 2)
  (v c z f H V y : PTm 1)

def requirements :=
  let N := farCutoff S n t
  let b := base S n t
  let d := count c (succ z) f
  let s := count c z f
  let A := accuracy b
  le one v ⋏ le one c ⋏ le f b ⋏ le (pw b (num 9)) (succ z) ⋏
    le one H ⋏ le (v*V) (succ (fstT y)*d*d*A*(A+one)*H*H) ⋏
    (inst2 R zero y ≐ zero) ⋏
    rows q R P (succ (translates S n t M v s)) (rankFactor N b) v d s A H V y

theorem at_base
    (srcF : Γ ⊢[PRAAx] source S.leftModulus S.twist)
    (srcG : Γ ⊢[PRAAx] source S.rightModulus S.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces S t) n) :
    Γ ⊢[PRAAx] le two (base S n t) := by
  ipra_rcases SpreadWeightLogNear.far_cutoff_guards S n t srcF srcG large as ⟨hN,hQ,fit⟩
  refine le_trans ?_ (SpreadWeightLogLevel.weight_base_size _ _ hQ hN fit)
  have k : Γ ⊢[PRAAx] le two (pw two (num 81)) := by ipra_pow_le
  have m := pw_one_le (le_trans Common.one_le_two hN) (num 40)
  exact le_congr (Common.mul_one_right _) (.eqRefl _) (Common.mul_le_mul k m)

theorem observations
    (srcF : Γ ⊢[PRAAx] source S.leftModulus S.twist)
    (srcG : Γ ⊢[PRAAx] source S.rightModulus S.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces S t) n)
    (input : Γ ⊢[PRAAx] requirements S n t M q R P v c z f H V y) :
    Γ ⊢[PRAAx] data S n t M q R P v (count c (succ z) f) (count c z f) f (succ z) H V y := by
  unfold requirements at input
  ipra_rcases input as ⟨hv,hc,hf,level,rest⟩
  ipra_rcases dimensions c z f (base S n t) hc (at_base S n t srcF srcG large) hf level as
    ⟨hd,sub,hZ,size,loss,_⟩
  exact .andI hv (.andI hd (.andI sub (.andI hZ (.andI size (.andI loss rest)))))

#print axioms observations

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedOrbit
