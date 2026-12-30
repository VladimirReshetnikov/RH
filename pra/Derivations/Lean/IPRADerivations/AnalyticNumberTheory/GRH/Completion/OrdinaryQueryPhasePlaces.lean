import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryEndpointSum
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryPhaseUnder
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryUnitResidual

/-! # Retaining the full phase deductions after the endpoint correction

The rank-one endpoint estimate absorbs the rounding cost at any positive
rank. This leaves 18 times the actual step count in the loss, as well as
all projector and pooled deductions. The range can end before the level
prime, since the outside divisor already accounts for its contribution. -/

set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 62500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra

open LeanProofs.IPRA.Analysis
open GeneralRankSignedPrimeOrderBudget (discountRowGeneral placeAllowanceGeneral
  place_allowance_general_eq)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open PrimeRemainderAdmissibleRanks (auxiliaryRank)
open Products (fact)
open RationalLogarithmRate (primeWeight prime_upper_split)
open SpreadSelectionCount (stepCount)
open TerminalDeterminantProduct (principal)
open TerminalGainWeight (column mask)
open TerminalOriginalGainTranspose (classOne)

variable {Γ : List (Fm PTm 1)} (q : Request) (r v M B L N : PTm 1)

def phaseDeductions (w : PTm 2) :=
  let z := sampleSource q M
  v*(auxiliaryRank cutoffCoordinate+z.rank)*ap2 (sumF (chargeBody q one*w)) N (var 0) +
    ap2 (sumF (pooledRow q r v*w)) N (var 0)

def phasePlaces (u : PTm 2) : ZT 1 :=
  let z := sampleSource q M
  let t := stepCount v one z.baseLogNum z.baseLogDen
  let D := orderScale q M
  ⟨D*z.rank*r*z.lifts*classOne z u N (var 0),
   D*phaseDeductions q r v M N (column B L) + z.rank*(num 18*t)*unitLoss z u N⟩

theorem phase_discount_lower (w : PTm 2) :
    let z := sampleSource q M
    let t := stepCount v one z.baseLogNum z.baseLogDen
    Γ ⊢[PRAAx] le (orderScale q M*phaseDeductions q r v M N w +
      z.rank*(r+num 18*t)*unitLoss z w N)
      (ap2 (sumF (rankedDiscountRow q r v M*w)) N (var 0)) := by
  intro z t
  let a := two*z.lifts*z.placeCount*z.base
  let extra := orderScale q M*(samplePower q*r)*ap2
    (sumF (eqb (var 0) (Syn.shift z.exceptionPrime)*Syn.shift a*w)) N (var 0)
  refine le_congr (.eqRefl _) ?_ (le_add_right _ extra)
  dsimp only [phaseDeductions,unitLoss,extra]
  ipra_sum_lin on N [_hi]
  simp only [inst2_vars,rankedDiscountRow,discountRowGeneral,a,t,z,Syn.shift,
    PTm.subst_mul,PTm.subst_add,PTm.subst_num]
  ipra_ring

theorem ranked_price_le_places
    (hr : Γ ⊢[PRAAx] le one r) (paid : Γ ⊢[PRAAx] endpointsPaid q M B L N) :
    Γ ⊢[PRAAx] zle (rankedPrice q r v M B L N)
      (ZT.ofNat B*phasePlaces q r v M B L N (column B L)) := by
  let z := sampleSource q M
  let w := column B L
  let D := orderScale q M
  let F := ap2 (sumF (selectionRow q M*primeWeight B L)) N (var 0)
  have pay := le_congr (congrMul (.eqRefl D) (endpoint_sum q M B L N)) (.eqRefl _) paid
  have split := prime_upper_split (Γ := Γ) (rankedAllowanceRow q r M) B L N
  have pos := split.eqSymm.eqTrans (place_allowance_general_eq D r (samplePower q)
    z.rank z.lifts (principal z) (selectionRow q M) B L N)
  have neg := phase_discount_lower (Γ := Γ) q r v M N w
  have main := principal_fubini (Γ := Γ) z w N (var 0)
  dsimp only [placeAllowanceGeneral] at pos
  ipra_zle [rankedPrice,phasePlaces,unitLoss,w,D,F,z]
    𝔞 r*sl pay + 𝔞 B*sl neg + 𝔞 (D*num 3*F)*sl hr
    with -natEq pos - 𝔞 (D*z.rank*r*z.lifts*B)*natEq main

#print axioms phase_discount_lower
#print axioms ranked_price_le_places

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
