import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexCalibratedAddresses
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexMirrorReserve
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexQuadraticReadback

/-! Install the Gaussian field and its positive imaginary label.
The reflected construction supplies the partner list and the mesh.
Only the original Gram floor and the two frame dimensions enter
the analytic comparison. -/

set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 28500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex.RegularWitness

open_ipra
open LeanProofs.IPRA.Analysis
open PrimeRemainderPairedSourceConfiguration (Inputs)
open RationalGaussianQuadratic (reflection)
open TerminalLatticeSample (comparisonAt fieldInput gramFloor independentAt quadraticField quadratic_field
  gaussianLabel gaussian_label gaussian_certified)

variable {Γ : List (Fm PTm 1)} (w : RegularWitness) (S : Inputs) (t D K U : PTm 1)

def withQuadraticField : RegularWitness :=
  { w with frame := { w.frame with trace := quadraticField w.frame.trace, i := gaussianLabel } }

def quadraticFrame := w.withQuadraticField.reflected S t D K U reflection

def quadraticChecks :=
  let b := (w.quadraticFrame S t D K U).quotedSelection S t D K
  let e := b.frame
  le one e.trace.rows ⋏ le one e.trace.coordinates ⋏
    gramFloor e.trace e.cut (b.selectedRank S t D) e.u gaussianLabel U

theorem quadratic_orbit :
    w.withQuadraticField.orbit.orbitData S t D = w.orbit.orbitData S t D := by
  simp only [withQuadraticField,quadraticField,orbit,
    OrbitWitness.orbitData,OrbitWitness.basicData,OrbitWitness.sourceShape,OrbitWitness.matrixData]

theorem quadratic_input (L r : PTm 1) :
    Γ ⊢[PRAAx] fieldInput w.withQuadraticField.orbit.profile L r :=
  quadratic_field w.orbit.profile L r

theorem quadratic_addresses
    (ranks : Γ ⊢[PRAAx] le one (w.orbit.selectedRank S t D) ⋏
      le (w.orbit.selectedRank S t D) w.orbit.frame.trace.columns)
    (h : Γ ⊢[PRAAx] w.originalAddresses S t D) :
    Γ ⊢[PRAAx] (w.quadraticFrame S t D K U).orbit.addressTests S t D :=
  (w.withQuadraticField.reserved S t D K U reflection).calibrated_addresses S t D U reflection ranks h

theorem quadratic_reflection (h : Γ ⊢[PRAAx] w.quadraticChecks S t D K U) :
    Γ ⊢[PRAAx] w.withQuadraticField.reflectedChecks S t D K U reflection :=
  .andI h.andE₁ (.andI h.andE₂.andE₁ (.andI gaussian_label (.andI h.andE₂.andE₂ gaussian_certified)))

theorem frame_of_quadratic
    (hq : Γ ⊢[PRAAx] le two w.projection.span.q) (hp : Γ ⊢[PRAAx] le two w.projection.span.p)
    (ranks : Γ ⊢[PRAAx] le one (w.orbit.selectedRank S t D) ⋏
      le (w.orbit.selectedRank S t D) w.orbit.frame.trace.columns)
    (h : Γ ⊢[PRAAx] w.quadraticChecks S t D K U) :
    let b := (w.quadraticFrame S t D K U).quotedSelection S t D K
    let e := b.frame
    Γ ⊢[PRAAx] independentAt e.trace e.cut (b.selectedRank S t D) e.u e.i ⋏
      comparisonAt e.trace e.cut (b.selectedRank S t D) e.margin.filling e.J e.V e.u e.i :=
  w.withQuadraticField.frame_of_reflected S t D K U reflection hq hp ranks
    (w.quadratic_input _ _) (w.quadratic_reflection S t D K U h)

#print axioms quadratic_addresses
#print axioms quadratic_orbit
#print axioms frame_of_quadratic

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex.RegularWitness
