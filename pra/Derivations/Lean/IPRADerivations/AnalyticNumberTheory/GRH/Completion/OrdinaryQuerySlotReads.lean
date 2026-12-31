import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQuerySlotTests
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnTupleLiftReading

/-! # Local actions of the ordinary group point

At both primes read the actual point on the chosen label. Each
component uses its own test row, integral only at that prime. -/

set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 78000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Analysis.RationalDoubleCoset (point twoPrimeRows)
open LeanProofs.IPRA.Analysis.RationalMatrixAlgebra (integralRect)
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Simultaneous
  (left right code code_valid)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open FinalLevelPlaceCount (fullCount)
open ModularArithmetic.ColumnFrames (codedAction tuple_read_at)
open ModularArithmetic.Jacobi (normSlots norm_test_at)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryMovingTrace (trace_basis_at_level)

namespace PrincipalSlots

def degree (x : PTm 1) := two*fullCount (num 18480) (inst1 cutoffCoordinate x)

def component (p x i : PTm 1) :=
  point twoPrimeRows (inst1 p x) (inst1 second x) (dimension x) (groupRow x i)

def groupCode (x i : PTm 1) :=
  code (inst1 first x) (inst1 second x) (inst1 width x) (inst1 places x) i

def leftTuple (x i : PTm 1) :=
  left (inst1 second x) (inst1 width x) (inst1 places x) (groupCode x i)

def rightTuple (x i : PTm 1) :=
  right (inst1 second x) (inst1 width x) (inst1 places x) (groupCode x i)

def reads (p x K i j t : PTm 1) :=
  codedAction (inst1 p x) (inst1 width x) (degree x) (residueRow p x K j) (component p x i) t j

end PrincipalSlots

open PrincipalSlots (first second places groupSize families tests input firstMatrix secondMatrix
  reads leftTuple rightTuple)

variable {M : PRAModel} {z : M.V} {x i j K L : PTm 1}

theorem dominatesAt.group_reads (hi : dominatesAt M z x) (g : lt i (groupSize x) ∈ theory M z)
    (hj : lt j (inst1 places x) ∈ theory M z) (ik : integralRect (inst1 first x) K one two ∈ theory M z)
    (il : integralRect (inst1 second x) L one two ∈ theory M z) :
    (reads first x K i j (leftTuple x i) ⋏ reads second x L i j (rightTuple x i)) ∈ theory M z := by
  have bd := hi.principal_parameters.1
  have q := hi.slot_families
  have rows := hi.slot_tests
  have e := hi.principal_read (firstMatrix normSlots x (inst1 (input first) x) i)
    (secondMatrix normSlots x (inst1 (input second) x) i)
  dsimp only [families] at q
  dsimp only [tests] at rows
  dsimp only at e
  unfold groupSize at g
  ipra_derive [bd,q,rows,e,g,hj,ik,il]
  have u := code_valid g
  have a := trace_basis_at_level _ (inst1 cutoffCoordinate x) (rank_twist_at x)
  ipra_obtain ⟨hp,hq,hm,pl,ql⟩ := bd
  exact .andI (tuple_read_at hp hm pl (a.weaken (List.nil_subset _)) u.andE₁ q.andE₁
    (norm_test_at rows.andE₁ hj ik) hj e.andE₁)
    (tuple_read_at hq hm ql (a.weaken (List.nil_subset _)) u.andE₂ q.andE₂
      (norm_test_at rows.andE₂ hj il) hj e.andE₂)

#print axioms dominatesAt.group_reads

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
