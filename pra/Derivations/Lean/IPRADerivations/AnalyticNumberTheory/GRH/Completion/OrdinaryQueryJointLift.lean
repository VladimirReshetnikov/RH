import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryShortInverse

/-! # Cancel the common jet count of the lift and the short columns

The lift has jet multiplicity v and the reciprocal column bound
subtracts r copies on the same mesh. Only the missing columns
pay this term. The principal jet and both level powers survive. -/

set_option autoImplicit false
set_option maxHeartbeats 6820000
set_option maxRecDepth 66000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.NormPair

open_ipra

open LeanProofs.IPRA.Analysis
open FinalLevelPlaceCount (fullCount)
open FinalLevelTargetPower (levelPower)
open GaussianCoefficientNameBounds (unit)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open PrimeRemainderAdmissibleRanks (auxiliaryRank)
open PrimeRemainderCofinalPlaces (totalPlaceCount)
open PrimeRemainderHarmonicBound (logNum)
open Products (fact)
open TerminalGainArchScaledJet (jet)
open TerminalRateDiagramBalance (inverseColumn)
open TerminalRateDirection (periodAt jets)
open TerminalRateJetCenter (precision)

variable {Γ : List (Fm PTm 1)} (w : NormPair) (q : Request) (r v e : PTm 1)

def jointLiftPrice :=
  let s := q.movingInputs
  let x := cutoffCoordinate
  let t := movingOrder q.tailOrder
  let z := principalData q q.tailOrder one
  let f := fullCount s.leftModulus x
  let c := totalPlaceCount x
  let E := levelPower f
  let G := unit (precision x)
  let a := x*z.base
  let h := f*z.lifts*pw (auxiliaryRank x) (num 8)
  let I := fieldDiscriminant s
  let fee := w.factors.price q
  let M := fee.mesh
  let L := fee.horizon
  let K := liftCoefficient q
  let F := fact L
  let Y := logNum M F z.exceptionPrime
  let H := jet M L E (periodAt s x t I M L) a
  let J := jets s x t (w.factors.precision q) I M L
  ZT.ofNat (K*e*monus v r*z.lifts*z.rank*J + F*(num 5*(e*z.lifts*v)*K*E*(f*z.base)+num 4) +
    K*e*r*(E*a*c*Y+num 4*E*F*(f*a))) -
    ZT.ofNat (K*e*r*(z.lifts*c*H+E*h*Y)+F*(e*z.lifts*v)*E*G*liftSourceCost q)

theorem joint_lift_price
    (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) q.N)
    (guard : Γ ⊢[PRAAx] q.supplyGuard q.tailOrder) (rv : Γ ⊢[PRAAx] le r v) :
    let F := fact (w.factors.price q).horizon
    Γ ⊢[PRAAx] zle (ZT.ofNat F*(liftOrder q v e+ZT.ofNat one) +
      ZT.ofNat (liftCoefficient q*e*r)*w.shortInversePrice q) (w.jointLiftPrice q r v e) := by
  intro F
  let s := q.movingInputs
  let x := cutoffCoordinate
  let t := movingOrder q.tailOrder
  let z := principalData q q.tailOrder one
  let fee := w.factors.price q
  let J := jets s x t (w.factors.precision q) (fieldDiscriminant s) fee.mesh fee.horizon
  have lift := w.lift_order_upper q v e hN guard
  ipra_zle [jointLiftPrice,shortInversePrice,inverseColumn,liftCoefficient,liftSourceCost,F,J,
    s,x,t,z,fee] zsl lift with
    -𝔞 (liftCoefficient q*e*z.lifts*z.rank*J)*natEq (eq_add_of_le rv)

#print axioms joint_lift_price

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.NormPair
