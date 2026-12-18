import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexMeasuredPrice

/-! # Install the radii and precision of the measured frame

Compute the two Gram radii and the lower denominator at the sole
degree-one label. The chosen logarithm order prices both uniform
corrections and the two matrix bounds at once. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 42000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex.OrbitWitness

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open FinalLevelPlaceCount (fullCount)
open NearRowsCofinal (cutoffCoordinate)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open RationalPolynomialDiagonal (amount_nonzero)
open RationalPrimeValuation (prescribed_nonzero)
open TerminalIndexStack.BasisExponents (gamma_nonzero)
open TerminalLatticeSample (advanceHeight compile estimates identity_compile linearDenominator
  origin_at_zero ratioData sides_of_origin referenceAt)
open TerminalRateAccount (Radii rates geometry_of_product)
open TerminalRateClearing (denominator)
open TerminalReferenceGram (budget filling_bound)

variable {Γ : List (Fm PTm 1)} (w : OrbitWitness) (S : Inputs) (t D : PTm 1)

def directOrder :=
  let a := w.measuredUnits S t D
  (w.directRadii S t D).order (a.measuredGamma S t D) (w.directVolume S t D)
    (denominator S cutoffCoordinate t w.M)

def directLower :=
  let e := (w.directBasis S t D).frame
  linearDenominator e.trace e.cut (w.selectedRank S t D)

def directSeed : OrbitWitness :=
  let a := w.measuredUnits S t D
  let b := w.directRadii S t D
  let d := denominator S cutoffCoordinate t w.M
  let e := (w.directBasis S t D).frame
  let f := e.trace
  let V := advanceHeight f e.cut (budget f.filling f.rows f.coordinates) (w.directLower S t D)
  { a with frame := { a.frame with
    arch := b.install (w.directOrder S t D) w.frame.arch d
    margin := { w.frame.margin with selected := b.selected, short := b.short }
    V := V } }

def directFinal :=
  (w.directSeed S t D).measuredAssembly S t D (w.directOrder S t D)

def directProfile :=
  let a := w.measuredUnits S t D
  ratioData a.measuredProfile a.frame.cut

def directOffset := length ((w.measuredUnits S t D).measuredList S t D)

theorem direct_positive : Γ ⊢[PRAAx] (w.directRadii S t D).positive :=
  Radii.matrix_positive _ _ _ _ _ _

theorem direct_packets (hr : Γ ⊢[PRAAx] le (w.selectedRank S t D) w.frame.trace.columns) :
    let e := (w.directFinal S t D).frame
    let c := compile e.trace e.cut (w.selectedRank S t D) e.u
    Γ ⊢[PRAAx] c.conjugate ≐ c.original := by
  intro e c
  exact identity_compile (w.directProfile S t D) e.cut (w.selectedRank S t D)
    (w.directOffset S t D) e.u (w.measuredSize S t D) (w.direct_size S t D) hr

theorem direct_estimates (hd : Γ ⊢[PRAAx] le one (denominator S cutoffCoordinate t w.M))
    (hr : Γ ⊢[PRAAx] le (w.selectedRank S t D) w.frame.trace.columns) :
    let e := (w.directFinal S t D).frame
    let r := w.selectedRank S t D
    let rate := rates e.arch (denominator S cutoffCoordinate t w.M) e.trace.columns
    Γ ⊢[PRAAx] estimates e.trace e.cut r rate e.margin e.u := by
  intro e r rate
  let a := w.measuredUnits S t D
  let b := w.directRadii S t D
  let k := w.directOrder S t D
  have strict := b.strict_pair k e.trace.columns w.frame.arch (a.measuredGamma S t D)
    (w.directVolume S t D) hd (w.direct_positive S t D)
  have origin := (origin_at_zero (Γ := Γ) e.trace e.cut r e.u e.margin rfl).mpr
    (Radii.matrix_side one (referenceAt e.trace e.cut r zero zero) (e.trace.rows*e.trace.classes)
      e.trace.columns r zero)
  have sides := sides_of_origin (compile e.trace e.cut r e.u) r e.margin rfl (w.direct_packets S t D hr) origin
  exact (w.directSeed S t D).measured_estimates S t D k (le_refl one) hd
    (.andI (filling_bound e.trace.filling e.trace.rows e.trace.coordinates)
      (.andI strict.andE₁ (.andI strict.andE₂ sides)))

theorem direct_geometry (hf : Γ ⊢[PRAAx] le one (fullCount S.leftModulus cutoffCoordinate))
    (hd : Γ ⊢[PRAAx] le one (denominator S cutoffCoordinate t w.M))
    (hp : Γ ⊢[PRAAx] le one w.frame.power) (h : Γ ⊢[PRAAx] w.directProduct S t D) :
    Γ ⊢[PRAAx] (w.directFinal S t D).rateGeometry S t D := by
  let a := w.measuredUnits S t D
  refine RegularWitness.geometry_of_arch S t D (w.directFinal S t D) (le_refl one) hp rfl rfl ?_
  exact geometry_of_product S t w.M D (w.selectedRank S t D) w.frame.trace.columns
    (w.directChart S t D) (w.directRadii S t D) w.frame.arch (a.measuredGamma S t D)
    (w.directVolume S t D) hf hd (w.direct_positive S t D)
    (gamma_nonzero a.measuredProfile a.frame.cut (w.selectedRank S t D))
    (amount_nonzero _ (prescribed_nonzero _ _ _) (prescribed_nonzero _ _ _)) h

#print axioms direct_estimates
#print axioms direct_geometry

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex.OrbitWitness
