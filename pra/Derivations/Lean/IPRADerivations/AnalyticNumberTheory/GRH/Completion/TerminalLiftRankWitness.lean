import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPointWitness
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftStabilizer

/-! # Composing transports at a computed rank of the ordinary lift

Read the level data at the original input. The rank tag, the three
indices and the transports may all depend on the enlarged generator. -/

set_option autoImplicit false
set_option maxHeartbeats 4900000
set_option maxRecDepth 65000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftLevel

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.ClockedDescent (inst1_congr)
open LeanProofs.IPRA.Foundations.GeneratedModels
open LeanProofs.IPRA.Foundations.GeneratedModels.FirstCover (Matches)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open FinalLevelPlaceCount (fullCount)
open OrdinaryMovingTrace (atLevel rankInput rankCount rankValue rankInput_at rankValue_at
  rankLevel_at inst1_E inst1_a inst1_C inst1_dimension inst1_weight metric_weight movingRelation)
open OrdinaryTwistParameter (coefficient)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open RationalDoubleCoset (threeMarks freeData subst_freeData pointWitness pointWitness_mul)
open RationalMatrixAlgebra (matMul matEq)
open SpreadRamifiedIndex (firstLevelPrime secondLevelPrime)
open TerminalGainArchCofinal (level)

variable {M : PRAModel} {x : M.V} (s : Inputs) (X t J : PTm 1)

def rankRelation (L V : PTm 2) :=
  movingRelation (.rows threeMarks) L V (rankInput s.twist) (rankInput X) rankValue
    (rankLevelProgram s X t J)

def rankWitness (L V : PTm 2) :=
  let d := rankInput s.twist
  let T := atLevel d (rankInput X)
  let f := fullCount (num 18480) (rankInput X)
  pointWitness (.rows threeMarks) L V T.E T.a T.C rankValue (two*f) T.scale
    (rankLevelProgram s X t J) (f*f*(two+two*coefficient d))

variable {y r : PTm 1}

theorem projected_free_data
    (h : selectedFreeData s X t J ∈ theory M (M.tm.eval y ![x])) (r : PTm 1) :
    let z := pairT r y
    let u := sndT z
    let T := atLevel (rankInput s.twist) (rankInput X)
    let A := principalFactor s X t
    let B := extraFactor s X t J
    freeData (inst1 T.E z) (inst1 T.a z) (inst1 T.C z)
      (inst1 (two*fullCount (num 18480) (rankInput X)) z)
      (inst1 (firstLevelPrime s X t) u) (inst1 (secondLevelPrime s X t) u)
      (inst1 (level s X t J) u) (inst1 A.action u) (inst1 A.bar u) (inst1 B.action u)
      (inst1 B.bar u) (inst1 (rankCount X) u) ∈ theory M x := by
  let u := sndT (pairT r y)
  have e : M.tm.eval u ![x] = M.tm.eval y ![x] :=
    of_derivation (M := M) (x := x) .nil (snd_pair r y)
  rw [← e] at h
  have data := (pull M x u _).mpr h
  unfold selectedFreeData at data
  dsimp only at data ⊢
  rw [subst_freeData] at data
  rw [inst1_E,inst1_a,inst1_C,inst1_dimension,rankInput_at,rankInput_at,
    ← inst1_E,← inst1_a,← inst1_C,← inst1_dimension]
  exact data

theorem projected_rank_cap
    (hr : lt r (inst1 (rankCount X) y) ∈ theory M x) :
    let z := pairT r y
    le (inst1 rankValue z) (inst1 (rankCount X) (sndT z)) ∈ theory M x := by
  intro z
  rw [rankValue_at]
  ipra_derive [hr]
  exact le_congr (congrSucc (fst_pair r y).eqSymm)
    (inst1_congr (rankCount X) (snd_pair r y)).eqSymm hr

theorem rankWitness_mul {L V : PTm 2} {i j k : PTm 1}
    (h : selectedFreeData s X t J ∈ theory M (M.tm.eval y ![x]))
    (hr : lt r (inst1 (rankCount X) y) ∈ theory M x)
    (a : Matches M x (rankRelation s X t J L V) (pairT r y) i j)
    (b : Matches M x (rankRelation s X t J L V) (pairT r y) j k) :
    let z := pairT r y
    let W := rankWitness s X t J L V
    let m := inst1 rankValue z * inst1 (two*fullCount (num 18480) (rankInput X)) z
    Matches M x (rankRelation s X t J L V) z i k ∧
      matEq (matMul (inst3 W i j z) (inst3 W j k z) m m m) (inst3 W i k z) m m ∈ theory M x := by
  intro z W m
  have cap := projected_rank_cap (x := x) X hr
  unfold Matches rankRelation movingRelation at a b
  apply mem_and_iff.mp
  ipra_derive [data := projected_free_data s X t J h r,cap,a,b]
  refine pointWitness_mul data cap ?_ ?_ a b
  · rw [inst1_E,inst1_C,inst1_dimension,inst1_weight]
    exact metric_weight _ _
  · unfold rankLevelProgram
    rw [rankLevel_at,rankValue_at,inst1_dimension,rankInput_at]
    rfl

#print axioms projected_free_data
#print axioms projected_rank_cap
#print axioms rankWitness_mul

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftLevel
