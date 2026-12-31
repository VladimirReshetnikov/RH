import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQuerySlotReads
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnTupleLiftBorder

/-! # Reading the first block of the translated observation

The same group indices that specify the two auxiliary points
specify one product index. At each prime and label the first block
acts on the test row by that entry of the product, extended by
the identity on the remaining coordinates. -/

set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 82000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Analysis.RationalDoubleCoset (point codeRows twoPrimeRows)
open LeanProofs.IPRA.Analysis.RationalMatrixAlgebra (integralRect)
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Simultaneous
  (code_valid move move_lt)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open ModularArithmetic.ColumnFrames (borderAction border_product moved_tuples)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryMovingTrace (firstBlock first_block_at)
open PrimeRemainderAdmissibleRanks (nearRank auxiliaryRank)
open TerminalNullChoice.Stage (rowRank)

namespace PrincipalSlots

def productIndex (x i k : PTm 1) :=
  move false (inst1 first x) (inst1 second x) (inst1 width x) (inst1 places x) i k

def groupBlock (x i k : PTm 1) :=
  firstBlock twoPrimeRows twoPrimeRows (inst1 cutoffCoordinate x)
    (inst1 second x) (inst1 second x) (groupRow x i) (groupRow x k)

def productReads (p x K i k j t : PTm 1) :=
  let X := inst1 cutoffCoordinate x
  let m := auxiliaryRank X
  let d := rowRank X (nearRank X)*degree x
  let b := groupBlock x i k
  let V := point codeRows (inst1 p x) (fstT b) d (sndT b)
  borderAction (inst1 p x) m (nearRank X*(num 5*m)) (degree x) (residueRow p x K j) V t j

end PrincipalSlots

open PrincipalSlots (first second places groupSize groupRow productIndex productReads leftTuple rightTuple)

variable {M : PRAModel} {z : M.V} {x i k j K L : PTm 1}

theorem dominatesAt.group_product (hi : dominatesAt M z x)
    (g : lt i (groupSize x) ∈ theory M z) (h : lt k (groupSize x) ∈ theory M z) :
    lt (productIndex x i k) (groupSize x) ∈ theory M z := by
  have bd := hi.principal_parameters.1
  unfold groupSize at g h
  ipra_derive [bd,g,h]
  exact move_lt false bd.andE₁.andE₁ bd.andE₂.andE₁.andE₁ g h

theorem dominatesAt.group_block_reads (hi : dominatesAt M z x)
    (g : lt i (groupSize x) ∈ theory M z) (h : lt k (groupSize x) ∈ theory M z)
    (hj : lt j (inst1 places x) ∈ theory M z) (ik : integralRect (inst1 first x) K one two ∈ theory M z)
    (il : integralRect (inst1 second x) L one two ∈ theory M z) :
    let v := productIndex x i k
    (productReads first x K i k j (leftTuple x v) ⋏
      productReads second x L i k j (rightTuple x v)) ∈ theory M z := by
  have bd := hi.principal_parameters.1
  have dim := hi.principal_parameters.2.2
  have a := hi.group_reads g hj ik il
  have b := hi.group_reads h hj ik il
  unfold groupSize at g h
  dsimp only
  ipra_derive [bd,dim,g,h,hj,a,b]
  ipra_obtain ⟨hp,hq,hm,pl,ql⟩ := bd
  have u := code_valid g
  have v := code_valid h
  have prod := moved_tuples hp.andE₁ hq.andE₁ g h
  exact .andI (border_product hp hm pl u.andE₁ v.andE₁ hj a.andE₁ b.andE₁ prod.andE₁ dim
    (first_block_at twoPrimeRows twoPrimeRows (inst1 cutoffCoordinate x) (inst1 first x)
      (inst1 second x) (inst1 second x) (groupRow x i) (groupRow x k)))
    (border_product hq hm ql u.andE₂ v.andE₂ hj a.andE₂ b.andE₂ prod.andE₂ dim
      (first_block_at twoPrimeRows twoPrimeRows (inst1 cutoffCoordinate x) (inst1 second x)
        (inst1 second x) (inst1 second x) (groupRow x i) (groupRow x k)))

#print axioms dominatesAt.group_product
#print axioms dominatesAt.group_block_reads

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
