import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexMirrorCalibration

/-! # Compute the mesh for the calibrated generator before sampling

Use the final list, filling bound and Gram price to choose a reserve.
Changing the reserve affects the sampling mesh but leaves those inputs
unchanged. Thus the calibration precision requires no extra hypothesis. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 25000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex.RegularWitness

open_ipra
open LeanProofs.IPRA.Analysis
open PrimeRemainderPairedSourceConfiguration (Inputs)
open TerminalLatticeSample (comparisonAt fieldInput gramFloor independentAt)
open TerminalLatticeSample.Pairing (certified)
open TerminalTraceGram (Data)
open private OrbitWitness.selectedParam from
  IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexWitness

variable {Γ : List (Fm PTm 1)} (w : RegularWitness) (S : Inputs) (t D K U C : PTm 1)

def meshReserve :=
  let e := ((w.calibrated S t D U C).quotedSelection S t D K).frame
  partnerMesh w.frame.cut C e

def reserved : RegularWitness :=
  { w with frame := { w.frame with u := w.meshReserve S t D K U C } }

def reflected := (w.reserved S t D K U C).calibrated S t D U C

def reflectedChecks :=
  let b := (w.reflected S t D K U C).quotedSelection S t D K
  let e := b.frame
  let a := e.trace
  le one a.rows ⋏ le one a.coordinates ⋏ lt e.i a.degree ⋏
    gramFloor a e.cut (b.selectedRank S t D) e.u e.i U ⋏
    certified a.generator C a.degree e.i

private theorem same_price (x : PTm 1) :
    let a := { w with frame := { w.frame with u := x } }
    a.meshReserve S t D K U C = w.meshReserve S t D K U C := by
  intro a
  simp only [a,meshReserve,partnerMesh,partnerPrecision,calibrated,withPartners,
    withPrefix,prefixMap,withMirror,mirrorSeed,mirrorSize,withGramHeight,gramHeight,
    quotedSelection,uniformQuote,uniformRatios,selected,prepared,computedRatios,withRatios,orbit,
    OrbitWitness.withBasis,OrbitWitness.profile,OrbitWitness.withRatios,OrbitWitness.selectedRank,
    OrbitWitness.scheduledSteps,OrbitWitness.selectedParam,OrbitWitness.selectedBasis,
    OrbitWitness.auxiliaryNumerator,OrbitWitness.unitDenominator,OrbitWitness.uniformNumerator,
    OrbitWitness.basisAllowance,OrbitWitness.readerPrice,OrbitWitness.horizon,
    TerminalLatticeSample.signedRadii,TerminalLatticeSample.mirrorTrace,Data.withBasis,
    TerminalLatticeSample.ratioData]

theorem reserve_paid :
    let e := ((w.reflected S t D K U C).quotedSelection S t D K).frame
    Γ ⊢[PRAAx] le (partnerMesh w.frame.cut C e) e.u := by
  intro e
  let z := w.reflected S t D K U C
  let b := (z.uniformQuote S t D K).uniformRatios S t D
  have h := b.selected_reserve (Γ := Γ) S t D
  have paid : Γ ⊢[PRAAx] le (w.meshReserve S t D K U C) e.u := h
  rw [← w.same_price S t D K U C (w.meshReserve S t D K U C)] at paid
  exact paid

theorem frame_of_reflected
    (hq : Γ ⊢[PRAAx] le two w.projection.span.q) (hp : Γ ⊢[PRAAx] le two w.projection.span.p)
    (ranks : Γ ⊢[PRAAx] le one (w.orbit.selectedRank S t D) ⋏
      le (w.orbit.selectedRank S t D) w.orbit.frame.trace.columns)
    (field : Γ ⊢[PRAAx] fieldInput w.orbit.profile w.orbit.frame.cut (w.orbit.selectedRank S t D))
    (checks : Γ ⊢[PRAAx] w.reflectedChecks S t D K U C) :
    let b := (w.reflected S t D K U C).quotedSelection S t D K
    let e := b.frame
    let r := b.selectedRank S t D
    Γ ⊢[PRAAx] independentAt e.trace e.cut r e.u e.i ⋏
      comparisonAt e.trace e.cut r e.margin.filling e.J e.V e.u e.i := by
  let a := w.reserved S t D K U C
  have ranks' : Γ ⊢[PRAAx] le one (a.orbit.selectedRank S t D) ⋏
      le (a.orbit.selectedRank S t D) a.orbit.frame.trace.columns := by
    simpa only [a,reserved,orbit,OrbitWitness.selectedRank,OrbitWitness.scheduledSteps,
      OrbitWitness.selectedParam] using ranks
  have field' : Γ ⊢[PRAAx] fieldInput a.orbit.profile a.orbit.frame.cut (a.orbit.selectedRank S t D) := by
    simpa only [a,reserved,orbit,OrbitWitness.profile,OrbitWitness.selectedRank,
      OrbitWitness.scheduledSteps,OrbitWitness.selectedParam] using field
  dsimp only [reflectedChecks] at checks
  ipra_rcases checks as ⟨hb,hn,hi,floor,cert⟩
  exact a.frame_of_calibration S t D K U C hq hp ranks' field'
    (.andI hb (.andI hn (.andI hi (.andI floor (.andI cert (w.reserve_paid S t D K U C))))))

#print axioms reserve_paid
#print axioms frame_of_reflected

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex.RegularWitness
