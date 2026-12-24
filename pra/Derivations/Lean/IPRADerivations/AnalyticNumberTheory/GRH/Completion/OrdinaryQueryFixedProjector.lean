import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryClearingPair

/-! # Projection integer before either rational norm

For a given degree and two class bounds, take the defect term
at the rank quotient and the class term at the full scale.
The integer itself uses neither norm, the selected dimension
nor the sample parameters. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 36000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open PrimeRemainderAdmissibleRanks (auxiliaryRank)
open SpreadRamifiedIndex (firstLevelPrime secondLevelPrime)
open TerminalRateHeckeBudget (classBound defectFactor defectInput)

variable {Γ : List (Fm PTm 1)} (q : Request)

def fixedProjector (e O J : PTm 1) :=
  let s := q.movingInputs
  let t := movingOrder q.tailOrder
  let x := cutoffCoordinate
  let z := principalData q q.tailOrder one
  let j := e*z.lifts*fact z.far
  let A := defectInput (firstLevelPrime s x t) (secondLevelPrime s x t) z.base (auxiliaryRank x)
  pw A (j*defectFactor z.placeCount z.lifts)*pw (NormPair.classFactor q O J) (j*z.rank)

theorem fixed_projector_fits (r v e g y O J : PTm 1)
    (guard : Γ ⊢[PRAAx] q.supplyGuard q.tailOrder)
    (odd : Γ ⊢[PRAAx] classBound O cutoffCoordinate)
    (classes : Γ ⊢[PRAAx] classBound J cutoffCoordinate) :
    Γ ⊢[PRAAx] (clearingPair q r v e g y).projectorSize q (fixedProjector q e O J) := by
  let w := clearingPair q r v e g y
  let z := principalData q q.tailOrder one
  let j := e*z.lifts*fact z.far
  have scale := (clearing_pair_scales q r v e g y guard).andE₁
  have eq : Γ ⊢[PRAAx] w.projector q j O J ≐ fixedProjector q e O J :=
    congrMul (.eqRefl _) (congrAp2 powF scale (.eqRefl _))
  have h := w.projector_fits q j O J guard scale odd classes
  exact .andI (le_congr (.eqRefl _) eq h.andE₁) (le_congr eq (.eqRefl _) h.andE₂)

#print axioms fixed_projector_fits

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
