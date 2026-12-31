import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryTwoPrimes
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnResidueSlots

/-! # From the finite group to the two auxiliary points

Fix a family of projectors at each prime. Each group element now
specifies both local isometries without further choices. Two such
elements supply the left and right points of the translated row. -/

set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 74000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Analysis.RationalDoubleCoset (twoPrimeRows localIsometry)
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Simultaneous
  (code total left right code_valid)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory mem_and_iff)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open ModularArithmetic.ColumnFrames (projectors tupleLift tuple_isometry)
open FinalLevelPlaceCount (fullCount)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryMovingTrace (atLevel trace_basis_at_level)

namespace PrincipalSlots

def families (S T : PTm 2) (x s t : PTm 1) :=
  let W := inst1 cutoffCoordinate x
  let U := atLevel (inst1 rankRequest.movingInputs.twist x) W
  let h := two*fullCount (num 18480) W
  let f := inst1 places x
  projectors S (inst1 first x) U.E U.a U.C h f s ⋏ projectors T (inst1 second x) U.E U.a U.C h f t

def groupSize (x : PTm 1) :=
  total (inst1 first x) (inst1 second x) (inst1 width x) (inst1 places x)

def assigned (S : PTm 2) (x p s g : PTm 1) :=
  let W := inst1 cutoffCoordinate x
  let U := atLevel (inst1 rankRequest.movingInputs.twist x) W
  tupleLift S p U.E U.C (inst1 width x) (two*fullCount (num 18480) W) (inst1 places x) s g

def firstMatrix (S : PTm 2) (x s i : PTm 1) :=
  let p := inst1 first x
  let q := inst1 second x
  let m := inst1 width x
  let f := inst1 places x
  assigned S x p s (left q m f (code p q m f i))

def secondMatrix (T : PTm 2) (x t i : PTm 1) :=
  let p := inst1 first x
  let q := inst1 second x
  let m := inst1 width x
  let f := inst1 places x
  assigned T x q t (right q m f (code p q m f i))

def localMatrix (p x A : PTm 1) :=
  let W := inst1 cutoffCoordinate x
  let U := atLevel (inst1 rankRequest.movingInputs.twist x) W
  localIsometry (inst1 p x) U.E U.a U.C (inst1 width x) (two*fullCount (num 18480) W) A

def assignedRow (S T : PTm 2) (x s t i : PTm 1) :=
  row x (firstMatrix S x s i) (secondMatrix T x t i)

end PrincipalSlots

open PrincipalSlots (families groupSize firstMatrix secondMatrix assignedRow matrix localMatrix first second)

variable {M : PRAModel} {z : M.V} {S T : PTm 2} {x s t i j b k : PTm 1}

theorem dominatesAt.assigned_local (hi : dominatesAt M z x)
    (q : families S T x s t ∈ theory M z) (g : lt i (groupSize x) ∈ theory M z) :
    (localMatrix first x (firstMatrix S x s i) ⋏ localMatrix second x (secondMatrix T x t i))
      ∈ theory M z := by
  have bd := hi.principal_parameters.1
  unfold groupSize at g
  dsimp only [families] at q
  ipra_derive [bd,q,g]
  have u := code_valid g
  have a := trace_basis_at_level _ (inst1 cutoffCoordinate x) (rank_twist_at x)
  ipra_obtain ⟨hp,hq,hm,pl,ql⟩ := bd
  exact .andI (tuple_isometry hp hm pl (a.weaken (List.nil_subset _)) u.andE₁ q.andE₁)
    (tuple_isometry hq hm ql (a.weaken (List.nil_subset _)) u.andE₂ q.andE₂)

theorem dominatesAt.assigned_matrices (hi : dominatesAt M z x)
    (q : families S T x s t ∈ theory M z) (g : lt i (groupSize x) ∈ theory M z) :
    matrix x (firstMatrix S x s i) ∈ theory M z ∧ matrix x (secondMatrix T x t i) ∈ theory M z := by
  have a := hi.assigned_local q g
  apply mem_and_iff.mp
  ipra_derive [a]
  exact .andI a.andE₁.andE₁ a.andE₂.andE₁

theorem dominatesAt.assigned_point (hi : dominatesAt M z x)
    (q : families S T x s t ∈ theory M z) (g : lt i (groupSize x) ∈ theory M z) :
    auxiliaryPoint twoPrimeRows x (inst1 second x) (assignedRow S T x s t i) ∈ theory M z := by
  obtain ⟨l,r⟩ := hi.assigned_matrices q g
  exact hi.principal_point l r

theorem dominatesAt.assigned_observation (hi : dominatesAt M z x)
    (q : families S T x s t ∈ theory M z) (hr : lt k (rowCount b x) ∈ theory M z)
    (g : lt i (groupSize x) ∈ theory M z) (h : lt j (groupSize x) ∈ theory M z) :
    observationEntries M z .lift b x (translatedEntry twoPrimeRows twoPrimeRows b x k
      (inst1 second x) (inst1 second x) (assignedRow S T x s t i) (assignedRow S T x s t j)) :=
  hi.translated_observation hr (hi.assigned_point q g) (hi.assigned_point q h)

#print axioms dominatesAt.assigned_local
#print axioms dominatesAt.assigned_matrices
#print axioms dominatesAt.assigned_point
#print axioms dominatesAt.assigned_observation

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
