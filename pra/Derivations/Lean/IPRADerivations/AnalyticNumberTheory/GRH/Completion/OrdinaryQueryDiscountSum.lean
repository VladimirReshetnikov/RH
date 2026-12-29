import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalPrimeWeightSplit
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryOrderSums
import IPRADerivations.Core.WeightedDeltaSum

/-! # Three contributions to the lower prime sum

Combine the two copies of the integral index with the original loss.
Read the extra contribution at the level prime as a single term.
The projector term retains the full charge at every included prime. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 42000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.WeightedFubini (weighted_delta)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open PrimeRemainderAdmissibleRanks (auxiliaryRank)
open RationalLogarithmRate (primeLowerWeight prime_lower_split)
open TerminalGainWeight (column)

variable {Γ : List (Fm PTm 1)} (q : Request) (M : PTm 1)

def sourceDiscount (w : PTm 2) (N : PTm 1) :=
  let z := sampleSource q M
  let fee := ap2 (sumF (chargeBody q one*w)) N (var 0)
  let loss := ap2 (sumF (z.signed.neg*w)) N (var 0)
  let level := (two*z.lifts*z.placeCount*z.base)*inst2 w z.exceptionPrime (var 0)
  orderScale q M*((auxiliaryRank cutoffCoordinate+z.rank)*fee+samplePower q*level)+
    z.rank*(one+num 18*orderSteps q M)*loss

theorem discount_sum (w : PTm 2) (N : PTm 1)
    (hN : Γ ⊢[PRAAx] lt (sampleSource q M).exceptionPrime N) :
    Γ ⊢[PRAAx] ap2 (sumF (discountRow q M*w)) N (var 0) ≐ sourceDiscount q M w N := by
  let z := sampleSource q M
  let R := auxiliaryRank cutoffCoordinate+z.rank
  let K := z.rank*(one+num 18*orderSteps q M)
  let a := two*z.lifts*z.placeCount*z.base
  have delta := weighted_delta w a hN
  refine Prf.eqTrans ?_ (congrAdd (congrMul (.eqRefl (orderScale q M))
    (congrAdd (.eqRefl (R*ap2 (sumF (chargeBody q one*w)) N (var 0)))
      (congrMul (.eqRefl (samplePower q)) delta)))
    (.eqRefl (K*ap2 (sumF (z.signed.neg*w)) N (var 0))))
  ipra_sum_lin on N [_hi]
  simp only [inst2_vars,discountRow,R,K,a,z,Syn.shift]
  ipra_ring

theorem lower_discount (B L N : PTm 1)
    (hN : Γ ⊢[PRAAx] lt (sampleSource q M).exceptionPrime N) :
    Γ ⊢[PRAAx] ap2 (sumF (discountRow q M*primeLowerWeight B L)) N (var 0) ≐
      B*sourceDiscount q M (column B L) N :=
  (prime_lower_split _ B L N).eqTrans (congrMul (.eqRefl _) (discount_sum q M _ N hN))

#print axioms discount_sum
#print axioms lower_discount

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
