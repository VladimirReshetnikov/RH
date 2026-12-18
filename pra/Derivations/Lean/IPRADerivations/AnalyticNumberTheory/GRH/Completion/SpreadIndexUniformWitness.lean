import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexUniformOrbit

/-! # The regular witness with uniform selected-column corrections

The determinant uses the same size, basis, and mesh calculations as
for an arbitrary pair of ratios. The volume numerator now carries
both signed prices, repeated at the selected rank. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 20800

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex.RegularWitness

open_ipra
open NearRowsCofinal (cutoffCoordinate)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open PrimeRemainderCenterName (source)
open PrimeWindowSupplyCofinal (cutoffWithSupply)
open PrimeWindowTowerFinalSubstitution (supplyThreshold)
open TerminalGainArchCofinal (level)
open TerminalGainCofinalSource (data)
open TerminalRateSelected (limit)
open TerminalStandardTail (valid)
open TerminalIndexStack.BasisExponents (gamma_live uniform_live)
open TerminalLatticeSample (fieldInput estimates independentAt comparisonAt)
open TerminalRateAccount (rates)
open TerminalRateClearing (denominator)
open private live_of_ratios from
  IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexRegularRatios
open private OrbitWitness.selectedParam from
  IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexWitness

variable {Γ : List (Fm PTm 1)} (w : RegularWitness) (S : Inputs) (t D : PTm 1)

def uniformRatios :=
  let o := w.orbit
  w.computedRatios S t D (o.auxiliaryNumerator S t D) o.unitDenominator
    (o.uniformNumerator S t D w.projection.span.reader) o.unitDenominator

def uniformAssembly : OrbitWitness :=
  let a := (w.uniformRatios S t D).selected S t D
  { a with frame := { a.frame with change := w.orbit.uniformMixed S t D w.projection.span.reader } }

def uniformTests :=
  let o := w.orbit
  let a := (w.uniformRatios S t D).selected S t D
  let e := a.frame
  let k := a.selectedRank S t D
  let rate := rates e.arch (denominator S cutoffCoordinate t w.M) e.trace.columns
  fieldInput o.profile o.frame.cut (o.selectedRank S t D) ⋏ o.addressTests S t D ⋏
    estimates e.trace e.cut k rate e.margin e.u ⋏ lt e.i e.trace.degree ⋏
    independentAt e.trace e.cut k e.u e.i ⋏
    comparisonAt e.trace e.cut k e.margin.filling e.J e.V e.u e.i ⋏ a.rateGeometry S t D

theorem trace_of_uniform (src : Γ ⊢[PRAAx] w.uniformTests S t D) :
    Γ ⊢[PRAAx] (w.uniformRatios S t D).traceTests S t D := by
  let o := w.orbit
  let J := w.projection.span.reader
  let r := o.selectedRank S t D
  let A := o.auxiliaryNumerator S t D
  let B := o.unitDenominator
  let V := o.uniformNumerator S t D J
  dsimp only [uniformTests] at src
  ipra_rcases src as ⟨field,_,est,hi,full,comp,_⟩
  have hm : Γ ⊢[PRAAx] le one o.profile.degree := field.andE₁
  have gamma := gamma_live o.profile o.frame.cut r hm
  have vol := uniform_live o.profile o.frame.cut r (o.basisAllowance S t D)
    (o.readerPrice J) (o.horizon S t D J) hm
  have live := live_of_ratios w S t D A B V B (o.packetExponents S t D A B V B)
    field (.orI₂ gamma) vol
  exact .andI live.andE₁ (.andI live.andE₂.andE₁ (.andI live.andE₂.andE₂
    (.andI est (.andI hi (.andI full comp)))))

theorem uniform_readings_eq :
    (w.uniformAssembly S t D).localReadings S t D =
      w.orbit.uniformReadings S t D w.projection.span.reader := by
  simp only [uniformAssembly,uniformRatios,computedRatios,withRatios,RegularWitness.orbit,selected,prepared,
    OrbitWitness.localReadings,OrbitWitness.uniformReadings,OrbitWitness.withBasis,
    OrbitWitness.withRatios,OrbitWitness.profile,OrbitWitness.selectedW,OrbitWitness.selectedRank,
    OrbitWitness.scheduledSteps,OrbitWitness.selectedParam,OrbitWitness.selectedBasis,
    OrbitWitness.uniformNumerator,OrbitWitness.auxiliaryNumerator,OrbitWitness.unitDenominator,
    TerminalLatticeSample.ratioData,TerminalTraceGram.Data.withBasis,TerminalTraceGram.Data.basisCut,
    TerminalIndexStack.BasisExponents.corrected,TerminalIndexStack.BasisExponents.uniformTrace,
    TerminalIndexStack.BasisExponents.uniformCut,TerminalIndexStack.BasisExponents.uniformTop,
    TerminalIndexStack.BasisExponents.uniformAmount]

theorem uniform_checked
    (left : S.leftModulus = num 18480)
    (sources : Γ ⊢[PRAAx] source S.leftModulus S.twist ⋏ source S.rightModulus S.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithSupply supplyThreshold S t) cutoffCoordinate)
    (div : Γ ⊢[PRAAx] dvd S.leftModulus (two*(S.twist+one)))
    (bounds : Γ ⊢[PRAAx] le one D ⋏ le D (limit S cutoffCoordinate))
    (ok : Γ ⊢[PRAAx] valid (data S cutoffCoordinate t w.M (level S cutoffCoordinate t D)) (var 0))
    (hq : Γ ⊢[PRAAx] le two w.projection.span.q) (hp : Γ ⊢[PRAAx] le two w.projection.span.p)
    (orbit : Γ ⊢[PRAAx] w.orbit.orbitData S t D)
    (src : Γ ⊢[PRAAx] w.uniformTests S t D) :
    Γ ⊢[PRAAx] (w.uniformAssembly S t D).checks S t D := by
  let v := w.uniformRatios S t D
  have same : v.orbit.orbitData S t D = w.orbit.orbitData S t D := by
    simp only [v,uniformRatios,computedRatios,withRatios,RegularWitness.orbit,OrbitWitness.withRatios,
      OrbitWitness.orbitData,OrbitWitness.basicData,OrbitWitness.sourceShape,OrbitWitness.matrixData]
  have tr := v.trace_of_tests S t D left sources large div bounds hq hp (same.symm ▸ orbit)
    (w.trace_of_uniform S t D src)
  have dim := tr.andE₂.andE₂.andE₁
  have ranks := w.orbit.rank_bounds S t D left sources large div bounds orbit
  dsimp only [uniformTests] at src
  ipra_rcases src as ⟨field,addr,_,_,_,_,pay⟩
  have places := w.orbit.uniform_readings S t D w.projection.span.reader ok field addr
    dim.andE₁ dim.andE₂.andE₂.andE₁ ranks.andE₁ ranks.andE₂ w.projection.span.reader_left orbit
  rw [← w.uniform_readings_eq] at places
  unfold OrbitWitness.checks
  have od : Γ ⊢[PRAAx] (w.uniformAssembly S t D).orbitData S t D := by
    simpa only [uniformAssembly,uniformRatios,computedRatios,withRatios,RegularWitness.orbit,selected,prepared,
      OrbitWitness.withRatios,OrbitWitness.withBasis,OrbitWitness.orbitData,OrbitWitness.basicData,
      OrbitWitness.sourceShape,OrbitWitness.matrixData,TerminalTraceGram.Data.withBasis,
      OrbitWitness.profile] using orbit
  refine .andI od.andE₁ (.andI od.andE₂.andE₁ (.andI od.andE₂.andE₂ (.andI ?_ (.andI places ?_))))
  · simpa only [uniformAssembly,v,OrbitWitness.traceData,OrbitWitness.selectedRank,
      OrbitWitness.selectedParam,OrbitWitness.scheduledSteps] using tr
  · simpa only [uniformAssembly,OrbitWitness.rateGeometry,OrbitWitness.selectedRank,
      OrbitWitness.selectedParam,OrbitWitness.scheduledSteps] using pay

#print axioms uniform_checked
#print axioms trace_of_uniform
#print axioms uniform_readings_eq

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex.RegularWitness
