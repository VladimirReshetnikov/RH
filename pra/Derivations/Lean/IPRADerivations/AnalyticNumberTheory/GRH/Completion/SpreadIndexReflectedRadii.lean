import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexMirrorReserve
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexRadiiProduct

/-! # Choose the logarithm precision before installing the mesh reserve

Calibration determines the coefficient tables. The reserve in the
reflected witness affects sampling alone, so all four fractions for
the product test are already available on the calibrated frame. -/

set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 42000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex.RegularWitness

open_ipra
open NearRowsCofinal (cutoffCoordinate)
open FinalLevelPlaceCount (fullCount)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open TerminalRateAccount (Radii)
open TerminalRateClearing (denominator)
open private OrbitWitness.selectedParam from
  IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexWitness

variable {Γ : List (Fm PTm 1)} (w : RegularWitness) (S : Inputs) (t D : PTm 1) (b : Radii) (U C : PTm 1)

def reflectedOrder := (w.calibrated S t D U C).radiiOrder S t D b

theorem order_reflected (k : PTm 1) :
    (w.reflected S t D k U C).radiiOrder S t D b = w.reflectedOrder S t D b U C := by
  simp only [reflectedOrder,radiiOrder,reflected,reserved,gammaAmount,uniformVolumeAmount,
    calibrated,withPartners,
    withPrefix,prefixMap,withMirror,mirrorSeed,mirrorSize,withGramHeight,gramHeight,
    uniformRatios,computedRatios,withRatios,orbit,
    OrbitWitness.withBasis,OrbitWitness.profile,OrbitWitness.withRatios,OrbitWitness.selectedRank,
    OrbitWitness.scheduledSteps,OrbitWitness.selectedParam,OrbitWitness.selectedBasis,
    OrbitWitness.auxiliaryNumerator,OrbitWitness.unitDenominator,OrbitWitness.uniformNumerator,
    OrbitWitness.basisAllowance,OrbitWitness.readerPrice,OrbitWitness.horizon,
    TerminalLatticeSample.mirrorTrace,TerminalTraceGram.Data.withBasis,
    TerminalLatticeSample.ratioData]

theorem reflect_radii (k : PTm 1) :
    (w.reflected S t D k U C).withRadii S t b k = (w.withRadii S t b k).reflected S t D k U C := by
  simp only [withRadii,reflected,reserved,meshReserve,partnerMesh,partnerPrecision,calibrated,withPartners,
    withPrefix,prefixMap,withMirror,mirrorSeed,mirrorSize,withGramHeight,gramHeight,
    quotedSelection,uniformQuote,uniformRatios,selected,prepared,computedRatios,withRatios,orbit,
    OrbitWitness.withBasis,OrbitWitness.profile,OrbitWitness.withRatios,OrbitWitness.selectedRank,
    OrbitWitness.scheduledSteps,OrbitWitness.selectedParam,OrbitWitness.selectedBasis,
    OrbitWitness.auxiliaryNumerator,OrbitWitness.unitDenominator,OrbitWitness.uniformNumerator,
    OrbitWitness.basisAllowance,OrbitWitness.readerPrice,OrbitWitness.horizon,
    TerminalLatticeSample.signedRadii,TerminalLatticeSample.mirrorTrace,TerminalTraceGram.Data.withBasis,
    TerminalLatticeSample.ratioData]

def pricedReflection :=
  let k := w.reflectedOrder S t D b U C
  (w.withRadii S t b k).reflected S t D k U C

def reflectionTests :=
  let k := w.reflectedOrder S t D b U C
  b.positive ⋏ (w.withRadii S t b k).reflectedChecks S t D k U C ⋏
    (w.pricedReflection S t D b U C).quoteSides S t D k ⋏ (w.reflected S t D k U C).productEstimate S t D b

theorem remainder_of_reflection
    (hf : Γ ⊢[PRAAx] le one (fullCount S.leftModulus cutoffCoordinate))
    (hd : Γ ⊢[PRAAx] le one (denominator S cutoffCoordinate t w.M))
    (h : Γ ⊢[PRAAx] w.reflectionTests S t D b U C) :
    Γ ⊢[PRAAx] (w.pricedReflection S t D b U C).quoteRemainder S t D (w.reflectedOrder S t D b U C) := by
  let k := w.reflectedOrder S t D b U C
  dsimp only [reflectionTests] at h
  ipra_rcases h as ⟨pos,_,sides,price⟩
  have rest := (w.reflected S t D k U C).remainder_of_product S t D b hf hd pos price
  dsimp only at rest
  rw [order_reflected,reflect_radii] at rest
  exact rest sides

#print axioms order_reflected
#print axioms reflect_radii
#print axioms remainder_of_reflection

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex.RegularWitness
