import IPRADerivations.Analysis.LinearAlgebra.Local.RationalScaledRestriction
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryProjectedProduct

/-! # Local orders from a marked operator before restriction

At each prime choose a signed order for the operator on the marked
span. Only the cost of clearing the scaled operator on that span is
deducted from the order times the dimension. -/

set_option autoImplicit false
set_option maxHeartbeats 5400000
set_option maxRecDepth 62500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra

open LeanProofs.IPRA.Analysis
open OrdinaryInvolutionQueryRule (Request)
open Primes (prime)
open RationalLocalClearing (restrictionCost scaled_restriction_floor)
open RationalMatrixScaling (scaleMat)
open RationalOrthogonalBasis (absorbBasis)
open RationalPrimeValuation (nonzero ratio value)

variable {Γ : List (Fm PTm 1)} (a : MarkedTest) (q : Request) (p : PTm 1) (t : ZT 1)

def MarkedTest.restrictionCharge :=
  let A := markedProjection q a.witness
  let b := A.span.target
  let V := absorbBasis A.span.metric zero A.maps.projector b zero b
  let U := scaleMat (ratio p t.neg t.pos) (A.testOperator a.H a.i a.x) b b
  restrictionCost p U V b b A.columns

theorem MarkedTest.order_of_restriction (guard : Γ ⊢[PRAAx] q.supplyGuard q.tailOrder)
    (hp : Γ ⊢[PRAAx] prime p) (nz : Γ ⊢[PRAAx] nonzero (a.det q)) :
    let A := markedProjection q a.witness
    Γ ⊢[PRAAx] zle (ZT.ofNat A.columns*t)
      (value p (a.det q) + ZT.ofNat (a.restrictionCharge q p t)) :=
  scaled_restriction_floor t hp (query_test_restricted q a.witness a.H a.i a.x guard) nz

theorem MarkedTest.split_of_restriction (r v e M y : PTm 1)
    (guard : Γ ⊢[PRAAx] q.supplyGuard q.tailOrder)
    (hp : Γ ⊢[PRAAx] prime p) (nz : Γ ⊢[PRAAx] nonzero (a.det q))
    (h : let A := markedProjection q a.witness
         Γ ⊢[PRAAx] zle (requiredOrder q r v e M p + ZT.ofNat (a.restrictionCharge q p t))
           (ZT.ofNat A.columns*t + value p y)) :
    Γ ⊢[PRAAx] localSplit q r v e M p (a.det q) y := by
  have low := a.order_of_restriction q p t guard hp nz
  unfold localSplit
  ipra_zle zsl low + zsl h

#print axioms MarkedTest.order_of_restriction
#print axioms MarkedTest.split_of_restriction

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
