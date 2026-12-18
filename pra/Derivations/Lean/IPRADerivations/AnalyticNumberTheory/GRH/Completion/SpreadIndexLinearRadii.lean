import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexLinearFrame
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexRadiiProduct

/-! # Price a rational frame without choosing an embedding or a partner

Choose the logarithm order from the linear frame. Installing the two
radii commutes with the identity mirror. The only lower estimate on
the sampled matrix is a Gram floor at label zero. -/

set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 36000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex.RegularWitness

open_ipra
open NearRowsCofinal (cutoffCoordinate)
open FinalLevelPlaceCount (fullCount)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open TerminalRateAccount (Radii)
open TerminalRateClearing (denominator)
open private OrbitWitness.selectedParam from
  IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexWitness

variable {Γ : List (Fm PTm 1)} (w : RegularWitness) (S : Inputs) (t D : PTm 1) (b : Radii) (U : PTm 1)

theorem linear_radii (k : PTm 1) :
    (w.linearFrame S t D U).withRadii S t b k = (w.withRadii S t b k).linearFrame S t D U := by
  simp only [withRadii,linearFrame,withLinearField,linearMap,withMirror,mirrorSize,mirrorSeed,
    withGramHeight,gramHeight,uniformRatios,computedRatios,withRatios,orbit,OrbitWitness.withBasis,
    OrbitWitness.profile,OrbitWitness.withRatios,OrbitWitness.selectedRank,
    OrbitWitness.scheduledSteps,OrbitWitness.selectedParam,OrbitWitness.selectedBasis,
    OrbitWitness.auxiliaryNumerator,OrbitWitness.unitDenominator,OrbitWitness.uniformNumerator,
    OrbitWitness.basisAllowance,OrbitWitness.readerPrice,OrbitWitness.horizon,
    TerminalLatticeSample.mirrorTrace,TerminalTraceGram.Data.withBasis,TerminalLatticeSample.ratioData]

def linearOrder := (w.linearFrame S t D U).radiiOrder S t D b

def pricedLinear := (w.withRadii S t b (w.linearOrder S t D b U)).linearFrame S t D U

def linearEstimates :=
  let k := w.linearOrder S t D b U
  b.positive ⋏ (w.withRadii S t b k).linearChecks S t D k U ⋏
    (w.pricedLinear S t D b U).quoteSides S t D k ⋏
    (w.linearFrame S t D U).productEstimate S t D b

theorem linear_quoted_field (k : PTm 1) :
    let a := ((w.linearFrame S t D U).uniformQuote S t D k).orbit
    Γ ⊢[PRAAx] TerminalLatticeSample.fieldInput a.profile a.frame.cut (a.selectedRank S t D) := by
  intro a
  simpa only [a,linearFrame,withLinearField,TerminalLatticeSample.linearField,withMirror,mirrorSeed,
    withGramHeight,uniformQuote,orbit,OrbitWitness.profile,TerminalLatticeSample.fieldInput,
    TerminalLatticeSample.fixed,TerminalCorrectedGram.Data.fieldTest,TerminalCorrectedGram.Data.F,
    TerminalLatticeSample.mirrorTrace] using w.linear_input (Γ := Γ) zero zero

theorem linear_caps
    (hq : Γ ⊢[PRAAx] le two w.projection.span.q) (hp : Γ ⊢[PRAAx] le two w.projection.span.p)
    (ranks : Γ ⊢[PRAAx] le one (w.orbit.selectedRank S t D) ⋏
      le (w.orbit.selectedRank S t D) w.orbit.frame.trace.columns)
    (addresses : Γ ⊢[PRAAx] w.originalAddresses S t D)
    (hf : Γ ⊢[PRAAx] le one (fullCount S.leftModulus cutoffCoordinate))
    (hd : Γ ⊢[PRAAx] le one (denominator S cutoffCoordinate t w.M))
    (h : Γ ⊢[PRAAx] w.linearEstimates S t D b U) :
    let k := w.linearOrder S t D b U
    Γ ⊢[PRAAx] (w.pricedLinear S t D b U).uniformCaps S t D k := by
  intro k
  let v := w.withRadii S t b k
  dsimp only [linearEstimates] at h
  ipra_rcases h as ⟨pos,checks,sides,price⟩
  have frame := v.frame_of_linear S t D k U hq hp ranks checks
  have addr := v.linear_addresses S t D U ranks addresses
  have rest := (w.linearFrame S t D U).remainder_of_product S t D b hf hd pos price
  dsimp only at rest
  rw [linear_radii] at rest
  exact (v.linearFrame S t D U).caps_of_quote S t D k
    (.andI (v.linear_quoted_field S t D U k) addr) (.andI (le_refl one) frame) (rest sides)

#print axioms linear_radii
#print axioms linear_caps

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex.RegularWitness
