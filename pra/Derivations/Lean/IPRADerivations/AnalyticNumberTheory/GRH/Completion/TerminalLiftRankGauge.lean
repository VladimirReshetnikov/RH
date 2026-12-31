import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalGaugeWitness
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftRankWitness

/-! # Normalizing an ordinary representative at a chosen prime

The class table uses the scale of the trace order. The support of the
normalized point uses the product of the three level primes. The
computed transport belongs to the comparison with the original scale. -/

set_option autoImplicit false
set_option maxHeartbeats 4900000
set_option maxRecDepth 65000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftLevel

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Foundations.GeneratedModels
open LeanProofs.IPRA.Foundations.GeneratedModels.FirstCover (Matches)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open FinalLevelPlaceCount (fullCount)
open OrdinaryMovingTrace (rankInput rankCount rankValue rankInput_at rankValue_at rankLevel_at
  inst1_E inst1_C inst1_dimension inst1_weight metric_weight movingRelation movingMask)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open RationalDoubleCoset (codeRows codeIndex activeRow pointWitness_gauge point pairChange
  gaugeMatrix gaugeCode)
open RationalMatrixAlgebra (matEq identityMat)
open SpreadRamifiedIndex (firstLevelPrime secondLevelPrime)
open TerminalGainArchCofinal (level)

variable {M : PRAModel} {x : M.V} (s : Inputs) (X t J : PTm 1)
variable {y r j l : PTm 1}

theorem rankWitness_gauge
    (h : selectedFreeData s X t J ∈ theory M (M.tm.eval y ![x]))
    (hr : lt r (inst1 (rankCount X) y) ∈ theory M x)
    (hp : prime l ∈ theory M x)
    (f : activeRow M x (movingMask codeRows codeIndex (rankInput s.twist) (rankInput X) rankValue)
      (pairT r y) j) :
    let z := pairT r y
    let m := inst1 rankValue z * inst1 (two*fullCount (num 18480) (rankInput X)) z
    let u := sndT z
    let K := inst1 (firstLevelPrime s X t) u * inst1 (secondLevelPrime s X t) u *
      inst1 (level s X t J) u
    let γ := gaugeMatrix codeRows l m (fstT j) (sndT j)
    let i := gaugeCode codeRows l m (fstT j) K (sndT j)
    let W := inst3 (rankWitness s X t J codeRows codeIndex) i j z
    Matches M x (rankRelation s X t J codeRows codeIndex) z i j ∧
      (matEq γ W m m ⋏ matEq (point codeRows l (fstT i) m (sndT i)) (identityMat m) m m ⋏
        matEq (pairChange codeRows codeIndex l m W i j z) (identityMat m) m m) ∈ theory M x := by
  intro z m u K γ i W
  have cap := projected_rank_cap (x := x) X hr
  unfold activeRow movingMask at f
  unfold Matches rankRelation movingRelation
  apply mem_and_iff.mp
  ipra_derive [data := projected_free_data s X t J h r,cap,hp,f]
  refine pointWitness_gauge hp data cap ?_ ?_ ?_ f
  · rw [inst1_E,inst1_C,inst1_dimension,inst1_weight]
    exact metric_weight _ _
  · unfold rankLevelProgram
    rw [rankLevel_at,rankValue_at,inst1_dimension,rankInput_at]
    rfl
  · rw [rankValue_at]
    exact Order.lt_succ_of_le (zero_le _)

#print axioms rankWitness_gauge

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftLevel
