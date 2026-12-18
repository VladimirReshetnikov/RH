import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexLinearRank

/-! State the product comparison on the same fixed data used for
the rank test. The two local corrections use the constant label. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 42000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex.RegularWitness

open_ipra
open NearRowsCofinal (cutoffCoordinate)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open TerminalGainArchCofinal (level)
open TerminalGainCofinalSource (data)
open TerminalRateAccount (Radii chart geometryAllowance)
open TerminalRateClearing (denominator)
open private OrbitWitness.selectedParam from
  IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexWitness

variable (w : RegularWitness) (S : Inputs) (t D : PTm 1) (b : Radii)

def fixedChart :=
  let a := w.linearBasis S t D
  let e := a.frame
  let o := data S cutoffCoordinate t a.M (level S cutoffCoordinate t D)
  chart e.trace e.cut (a.selectedRank S t D) o e.power (a.scheduledSteps S t D)
    a.maps.width a.maps.width zero zero

def fixedProduct :=
  let a := w.linearBasis S t D
  let z := w.withLinearField.mirrorSeed S t D (w.linearMap S t D)
  let C := w.fixedChart S t D
  let d := denominator S cutoffCoordinate t w.M
  let p := b.enclosure (z.gammaAmount S t D) (z.uniformVolumeAmount S t D) d C.auxiliary
  (geometryAllowance S t a.M D (a.selectedRank S t D) a.frame.trace.columns C).productTest p d

theorem linear_product (U : PTm 1) :
    (w.linearFrame S t D U).productEstimate S t D b = w.fixedProduct S t D b := by
  simp only [productEstimate,pricedSelection,fixedProduct,fixedChart,linearBasis,withRadii,linearFrame,withLinearField,linearMap,withMirror,mirrorSize,
    mirrorSeed,withGramHeight,quotedSelection,uniformQuote,uniformRatios,selected,prepared,
    computedRatios,withRatios,orbit,OrbitWitness.withBasis,OrbitWitness.profile,
    OrbitWitness.withRatios,OrbitWitness.selectedRank,OrbitWitness.scheduledSteps,
    OrbitWitness.selectedParam,OrbitWitness.selectedBasis,OrbitWitness.auxiliaryNumerator,
    OrbitWitness.unitDenominator,OrbitWitness.uniformNumerator,OrbitWitness.basisAllowance,
    OrbitWitness.readerPrice,OrbitWitness.horizon,TerminalLatticeSample.mirrorTrace,
    TerminalTraceGram.Data.withBasis,TerminalLatticeSample.ratioData,gammaAmount,uniformVolumeAmount]

#print axioms linear_product

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex.RegularWitness
