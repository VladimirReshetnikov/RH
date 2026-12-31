import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalRightPrimeMarks
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryWeightedProducts

/-! # Right multiplication at the ordinary lift level

Each multiplier is integral at its two support primes. The primary
mark is the repeated regular action of the conjugate norm factor.
The last mark lies outside the support of the multiplier. -/

set_option autoImplicit false
set_option maxHeartbeats 5900000
set_option maxRecDepth 83000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryMovingTrace (atLevel rank_level_for trace_basis_at_level)
open PrimeRemainderAdmissibleRanks (auxiliaryRank)
open PrincipalSlots (groupRow groupSize first second third degree conjugate liftTag
  extensionRank localMatrix)
open RationalDoubleCoset (integralPoint twoPrimeRows two_prime_integral_point subst_localIsometry
  threeData)
open RationalNormRows (lastRows)
open RationalStarAlgebraTraceForm (blockMetric)

variable {M : PRAModel} {z : M.V} {x k : PTm 1}

theorem dominatesAt.group_integral (hi : dominatesAt M z x)
    (h : lt k (groupSize x) ∈ theory M z) :
    let X := inst1 cutoffCoordinate x
    let T := atLevel (inst1 rankRequest.movingInputs.twist x) X
    integralPoint twoPrimeRows T.E T.a T.C (auxiliaryRank X) (degree x)
      (inst1 second x) (groupRow x k) ∈ theory M z := by
  have pq := hi.principal_parameters.2.1
  have dim := hi.principal_parameters.2.2
  have a := hi.assigned_local hi.slot_families h
  dsimp only [localMatrix] at a
  ipra_derive [pq,dim,a]
  have tr := trace_basis_at_level _ (inst1 cutoffCoordinate x) (rank_twist_at x)
  ipra_rw [dim] at a using [subst_localIsometry]
  exact two_prime_integral_point (tr.weaken (List.nil_subset _)) pq a.andE₁ a.andE₂

theorem dominatesAt.lift_marks (hi : dominatesAt M z x) :
    let d := degree x
    let r := extensionRank x
    (inst1 rankMarks (pairT (liftTag x) x) ≐ threeData (inst1 first x) (inst1 second x)
      (inst1 third x) (r*d) d (blockMetric (inst1 conjugate x) r d)
      (lastRows (inst1 extraConjugate x) r d)) ∈ theory M z := by
  ipra_derive [r := hi.lift_tag]
  exact rank_level_for cutoffCoordinate first second third conjugate extraConjugate
    (liftTag x) x r.andE₂

#print axioms dominatesAt.group_integral
#print axioms dominatesAt.lift_marks

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
