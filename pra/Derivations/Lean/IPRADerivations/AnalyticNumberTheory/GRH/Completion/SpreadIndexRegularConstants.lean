import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexScheduledConstants

/-! # Determinant inputs with computed gamma and volume ratios

The remaining arithmetic checks are an address range test and two
comparisons at each exceptional prime. The geometric estimates,
independence and comparison must hold for these particular ratios. -/

set_option autoImplicit false
set_option maxHeartbeats 940000
set_option maxRecDepth 16500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex.RegularWitness

open_ipra
open NearRowsCofinal (cutoffCoordinate)
open PrimeRemainderCenterName (source)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open PrimeWindowSupplyCofinal (cutoffWithSupply)
open PrimeWindowTowerFinalSubstitution (supplyThreshold)
open TerminalIndexStack.BasisExponents (gamma_live volume_live)
open TerminalLatticeSample (fieldInput estimates independentAt comparisonAt)
open TerminalRateAccount (rates)
open TerminalRateClearing (denominator)
open TerminalRateSelected (limit)

variable {Γ : List (Fm PTm 1)} (w : RegularWitness) (S : Inputs) (t D N : PTm 1)

def computedConstants :=
  let o := w.orbit
  w.computedRatios S t D (o.auxiliaryNumerator S t D) o.unitDenominator
    (o.volumeNumerator S t D w.projection.span.reader N) o.unitDenominator

def primaryTests :=
  let o := w.orbit
  let a := (w.computedConstants S t D N).selected S t D
  let e := a.frame
  let k := a.selectedRank S t D
  let rate := rates e.arch (denominator S cutoffCoordinate t w.M) e.trace.columns
  fieldInput o.profile o.frame.cut (o.selectedRank S t D) ⋏
    o.addressTests S t D ⋏ o.primaryAt S t D w.projection.span.reader N ⋏
    estimates e.trace e.cut k rate e.margin e.u ⋏ lt e.i e.trace.degree ⋏
    independentAt e.trace e.cut k e.u e.i ⋏
    comparisonAt e.trace e.cut k e.margin.filling e.J e.V e.u e.i ⋏ a.rateGeometry S t D

theorem scheduled_of_primary (src : Γ ⊢[PRAAx] w.primaryTests S t D N) :
    let o := w.orbit
    Γ ⊢[PRAAx] w.scheduledTests S t D (o.auxiliaryNumerator S t D) o.unitDenominator
      (o.volumeNumerator S t D w.projection.span.reader N) o.unitDenominator := by
  intro o
  have field := src.andE₁
  have hm : Γ ⊢[PRAAx] le one o.profile.degree := field.andE₁
  have gamma := gamma_live o.profile o.frame.cut (o.selectedRank S t D) hm
  have volume := volume_live o.profile o.frame.cut (o.selectedRank S t D) N
    (o.basisAllowance S t D) (o.readerPrice w.projection.span.reader) (o.blockPrice S t D) hm
  have prices := o.scheduled_of_primary S t D w.projection.span.reader N field
    src.andE₂.andE₁ src.andE₂.andE₂.andE₁
  exact .andI field (.andI (.orI₂ gamma) (.andI volume (.andI prices src.andE₂.andE₂.andE₂)))

theorem determinant_of_primary
    (left : S.leftModulus = num 18480)
    (sources : Γ ⊢[PRAAx] source S.leftModulus S.twist ⋏ source S.rightModulus S.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithSupply supplyThreshold S t) cutoffCoordinate)
    (div : Γ ⊢[PRAAx] dvd S.leftModulus (two*(S.twist+one)))
    (bounds : Γ ⊢[PRAAx] le one D ⋏ le D (limit S cutoffCoordinate))
    (h : Γ ⊢[PRAAx] w.orbit.orbitData S t D)
    (src : Γ ⊢[PRAAx] w.primaryTests S t D N) :
    Γ ⊢[PRAAx] (w.computedConstants S t D N).determinantTests S t D :=
  w.determinant_of_schedule S t D _ _ _ _ left sources large div bounds h
    (w.scheduled_of_primary S t D N src)

#print axioms scheduled_of_primary
#print axioms determinant_of_primary

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex.RegularWitness
