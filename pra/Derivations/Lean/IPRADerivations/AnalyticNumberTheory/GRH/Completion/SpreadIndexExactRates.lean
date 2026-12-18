import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleExactRadii

/-! # Necessary and sufficient scalar rates

Use the exact absolute value of the gamma multiplier as its intermediate
radius. For the volume radius use the reciprocal of the prime product
computed from the spare allowance. Changing the intermediate radii
recomputes the sample mesh, but leaves both label values unchanged. -/

set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 16500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex.RegularWitness

open_ipra
open LeanProofs.IPRA.Analysis
open NearRowsCofinal (cutoffCoordinate)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open RationalIntegerNormalization (normalize_preserves_value)
open RationalPrimeValuation (allowanceDenominator denominator_positive)
open TerminalIndexStack.BasisExponents (rightCost)
open TerminalLatticeSample (estimates matrixEstimates ratesFit exactRadii rates_necessary at_exact_margins)
open TerminalRateAccount (rates)
open TerminalRateClearing (denominator)

variable {Γ : List (Fm PTm 1)} (w : RegularWitness) (S : Inputs) (t D N : PTm 1)

def reserve :=
  let o := w.orbit
  o.basisAllowance S t D - rightCost o.profile o.frame.cut (o.selectedRank S t D)
    (var 0) (var 1) (o.readerPrice w.projection.span.reader) (o.blockPrice S t D)

def volumeDivisor := allowanceDenominator (w.reserve S t D) (var 0) N

def scalarLimits :=
  let a := (w.computedConstants S t D N).selected S t D
  let e := a.frame
  let z := rates e.arch (denominator S cutoffCoordinate t w.M) e.trace.columns
  ratesFit z (w.gammaAmount S t D) (w.volumeDivisor S t D N)

def exactMargins : RegularWitness :=
  let b := exactRadii w.frame.margin (w.gammaAmount S t D) (w.volumeDivisor S t D N)
  { w with frame := { w.frame with margin := b } }

private theorem volume_representation :
    Γ ⊢[PRAAx] RationalArithmetic.represents (w.volumeAmount S t D N)
      (ZT.ofNat one) (w.volumeDivisor S t D N) :=
  normalize_preserves_value (ZT.ofNat one) (w.volumeDivisor S t D N)
    (denominator_positive (w.reserve S t D) (var 0) N)

theorem scalar_necessary (hm : Γ ⊢[PRAAx] le one w.orbit.profile.degree)
    (h : let a := (w.computedConstants S t D N).selected S t D
         let e := a.frame
         let rate := rates e.arch (denominator S cutoffCoordinate t w.M) e.trace.columns
         Γ ⊢[PRAAx] estimates e.trace e.cut (a.selectedRank S t D) rate e.margin e.u) :
    Γ ⊢[PRAAx] w.scalarLimits S t D N := by
  let a := (w.computedConstants S t D N).selected S t D
  let e := a.frame
  let z := rates e.arch (denominator S cutoffCoordinate t w.M) e.trace.columns
  exact rates_necessary e.trace e.cut (a.selectedRank S t D) z e.margin e.u
    (w.gammaAmount S t D) (w.volumeAmount S t D N) (w.volumeDivisor S t D N) hm
    (w.selected_labels S t D N) (denominator_positive (w.reserve S t D) (var 0) N)
    (w.volume_representation S t D N) h

theorem primary_limits (h : Γ ⊢[PRAAx] w.primaryTests S t D N) :
    Γ ⊢[PRAAx] w.scalarLimits S t D N :=
  w.scalar_necessary S t D N h.andE₁.andE₁ h.andE₂.andE₂.andE₂.andE₁

theorem exact_estimates (hm : Γ ⊢[PRAAx] le one w.orbit.profile.degree)
    (h : Γ ⊢[PRAAx] w.scalarLimits S t D N) :
    let v := w.exactMargins S t D N
    let a := (v.computedConstants S t D N).selected S t D
    let e := a.frame
    let k := a.selectedRank S t D
    let rate := rates e.arch (denominator S cutoffCoordinate t w.M) e.trace.columns
    (Γ ⊢[PRAAx] matrixEstimates e.trace e.cut k rate e.margin e.u) →
      (Γ ⊢[PRAAx] estimates e.trace e.cut k rate e.margin e.u) := by
  intro v a e k rate mat
  exact at_exact_margins e.trace e.cut k rate e.margin e.u
    (w.gammaAmount S t D) (w.volumeAmount S t D N) (w.volumeDivisor S t D N) hm
    (v.selected_labels S t D N) (denominator_positive (w.reserve S t D) (var 0) N)
    (w.volume_representation S t D N) h mat rfl

#print axioms scalar_necessary
#print axioms primary_limits
#print axioms exact_estimates

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex.RegularWitness
