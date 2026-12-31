import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalSameChange
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryProductSend

/-! # The product comparison at the rank program of the class cover

At row index zero the frame has exactly the auxiliary rank. Use
its actual tag, including the bound on that tag, and specialize
the free third mark to the final rows of the extra norm factor. -/

set_option autoImplicit false
set_option maxHeartbeats 6800000
set_option maxRecDepth 84000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open_ipra
open LeanProofs.IPRA.ClockedDescent (inst1_congr)
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open OrdinaryMovingTrace (atLevel Frame rankCount rankValue rankValue_at rankLevel rankLevel_at
  rankRows subst_rankRows)
open PrimeRemainderAdmissibleRanks (auxiliaryRank nearRank)
open RationalDoubleCoset (twoPrimeRows threeMarks markedSend marked_change_data)
open RationalMatrixAlgebra (identityMat)
open RationalNormRows (lastRows)
open RationalStarAlgebraTraceForm (basisTraceGram)
open TerminalLiftLevel (extraFactor)

namespace OrdinaryMovingTrace

theorem rank_level_for (X p q n B D t x : PTm 1) {U : PTm 1} {Γ : List (Fm PTm 1)}
    (r : Γ ⊢[PRAAx] inst1 rankValue (pairT t x) ≐ U) :
    Γ ⊢[PRAAx] inst1 (rankLevel X p q n B D) (pairT t x) ≐
      rankRows (inst1 X x) (inst1 p x) (inst1 q x) (inst1 n x) U (inst1 B x) (inst1 D x) := by
  rw [rankLevel_at]
  rw [rankValue_at] at r
  have e := snd_pair (Γ := Γ) t x
  ipra_congr_app rankRows [inst1_congr X e,inst1_congr p e,inst1_congr q e,inst1_congr n e,
    r,inst1_congr B e,inst1_congr D e] using [subst_rankRows]

end OrdinaryMovingTrace

namespace OrdinaryInvolutionBounded

open PrincipalSlots (first second third degree groupRow groupSize productRow productIndex conjugate)

def auxiliaryTag (x : PTm 1) : PTm 1 :=
  inst2 (Frame.row.tag (inst1 cutoffCoordinate x)) zero (var 0)

def extraConjugate :=
  let s := rankRequest.movingInputs
  (extraFactor s cutoffCoordinate (movingOrder rankRequest.tailOrder) (fieldDiscriminant s)).bar

variable {M : PRAModel} {z : M.V} {x i k : PTm 1}

theorem dominatesAt.auxiliary_tag (hi : dominatesAt M z x) :
    (lt (auxiliaryTag x) (inst1 (rankCount cutoffCoordinate) x) ⋏
      inst1 rankValue (pairT (auxiliaryTag x) x) ≐ auxiliaryRank (inst1 cutoffCoordinate x)) ∈ theory M z := by
  ipra_derive [hw := hi.cutoff_40]
  have r := Frame.row.rank_at cutoffCoordinate x zero hw (zero_le _)
  exact .andI r.andE₁ (r.andE₂.eqTrans ((congrAdd (.eqRefl _) (zero_mul _)).eqTrans (add_zero _)))

theorem dominatesAt.group_rank_send (hi : dominatesAt M z x)
    (g : lt i (groupSize x) ∈ theory M z) (h : lt k (groupSize x) ∈ theory M z) :
    let X := inst1 cutoffCoordinate x
    let T := atLevel (inst1 rankRequest.movingInputs.twist x) X
    let U := auxiliaryRank X
    let d := degree x
    markedSend twoPrimeRows threeMarks T.E T.a (basisTraceGram T.E T.C d) U d (inst1 second x)
      (inst1 rankMarks (pairT (auxiliaryTag x) x)) (identityMat (U*d))
      (groupRow x (productIndex x i k)) (productRow x i k) ∈ theory M z := by
  let U := auxiliaryRank (inst1 cutoffCoordinate x)
  have a := hi.auxiliary_tag
  have send := hi.group_product_send (lastRows (inst1 extraConjugate x) U (degree x)) g h
  dsimp only
  ipra_derive [a,send]
  have e := OrdinaryMovingTrace.rank_level_for cutoffCoordinate first second third conjugate
    extraConjugate (auxiliaryTag x) x a.andE₂
  change _ ⊢[PRAAx] inst1 rankMarks (pairT (auxiliaryTag x) x) ≐ _ at e
  exact marked_change_data e send

#print axioms OrdinaryMovingTrace.rank_level_for
#print axioms dominatesAt.auxiliary_tag
#print axioms dominatesAt.group_rank_send

end OrdinaryInvolutionBounded
end LeanProofs.IPRA.AnalyticNumberTheory.GRH
