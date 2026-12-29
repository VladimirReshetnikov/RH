import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryAllowancePlaces
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryDiscountSum
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryOrderBudget

/-! # The cost of the upper endpoints

Reserve one copy of the loss for the harmonic endpoints and the
rounding on the selected rows. The rest of the loss, the level prime
and the projector charge still reduce the cost of the place sum. -/

set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 46000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Analysis
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open PrimeRemainderAdmissibleRanks (auxiliaryRank)
open Products (fact)
open RationalLogarithmRate (primeWeight)
open TerminalDeterminantProduct (principal)
open TerminalGainWeight (column mask)
open TerminalOriginalGainTranspose (classOne)

variable {Γ : List (Fm PTm 1)} (q : Request) (M B L N : PTm 1)

def endpointRow :=
  let z := sampleSource q M
  Syn.shift (z.rank*z.lifts*fact L)*(principal z*mask)+
    Syn.shift (two*samplePower q*z.lifts+num 3)*(selectionRow q M*primeWeight B L)

def endpointsPaid :=
  let z := sampleSource q M
  le (orderScale q M*ap2 (sumF (endpointRow q M B L)) N (var 0))
    (B*z.rank*ap2 (sumF (z.signed.neg*column B L)) N (var 0))

theorem endpoint_sum :
    let z := sampleSource q M
    Γ ⊢[PRAAx] ap2 (sumF (endpointRow q M B L)) N (var 0) ≐
      z.rank*z.lifts*fact L*ap2 (sumF (principal z*mask)) N (var 0)+
      (two*samplePower q*z.lifts+num 3)*ap2 (sumF (selectionRow q M*primeWeight B L)) N (var 0) := by
  intro z
  refine PairedSum.sum_scale2_of _ _ _ (.allImpI ?_)
  simp only [inst2_shift_var]
  exact .eqRefl _

def retainedDiscount (w : PTm 2) (n : PTm 1) :=
  let z := sampleSource q M
  let fee := ap2 (sumF (chargeBody q one*w)) n (var 0)
  let loss := ap2 (sumF (z.signed.neg*w)) n (var 0)
  let level := (two*z.lifts*z.placeCount*z.base)*inst2 w z.exceptionPrime (var 0)
  orderScale q M*((auxiliaryRank cutoffCoordinate+z.rank)*fee+samplePower q*level)+
    z.rank*(num 18*orderSteps q M)*loss

def placeNet : ZT 1 :=
  let z := sampleSource q M
  let w := column B L
  ⟨orderScale q M*(z.rank*z.lifts*classOne z w N (var 0)),retainedDiscount q M w N⟩

theorem order_total_le_places
    (hN : Γ ⊢[PRAAx] lt (sampleSource q M).exceptionPrime N)
    (paid : Γ ⊢[PRAAx] endpointsPaid q M B L N) :
    Γ ⊢[PRAAx] zle (orderTotal q M B L N) (ZT.ofNat B*placeNet q M B L N) := by
  have pos := place_allowance (Γ := Γ) q M B L N
  have neg := lower_discount q M B L N hN
  have eq := endpoint_sum (Γ := Γ) q M B L N
  unfold endpointsPaid at paid
  dsimp only [placeAllowance] at pos
  dsimp only [sourceDiscount] at neg
  ipra_zle [orderTotal,placeNet,retainedDiscount] sl paid
    with natEq neg - natEq pos + 𝔞 (orderScale q M)*natEq eq

#print axioms endpoint_sum
#print axioms order_total_le_places

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
