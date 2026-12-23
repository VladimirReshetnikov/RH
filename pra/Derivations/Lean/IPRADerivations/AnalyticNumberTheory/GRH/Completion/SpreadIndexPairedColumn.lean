import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexComputedSides
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexPairedGrid
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleColumn
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleDimensions

/-! # Unit global corrections for a pair of conjugate tables

Insert one unit before appending the selected basis. This leaves the
index computation unchanged and lets both global rates be zero. The
two local correction rows are still free to depend on the prime. -/

set_option autoImplicit false
set_option maxHeartbeats 3100000
set_option maxRecDepth 48000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex.OrbitWitness

open_ipra
open PrimeRemainderPairedSourceConfiguration (Inputs)
open TerminalLatticeSample.Pairing (certified)
open TerminalLatticeSample (coefficient_dimensions coefficientRank fieldInput grid
  sampleColumn source_of_field unitArch unitData unit_estimates)
open TerminalRateAccount (margins rates)

variable {Γ : List (Fm PTm 1)} (w : OrbitWitness) (S : Inputs) (t D C : PTm 1)

def pairedUnitOrbit : OrbitWitness :=
  let o := w.pairedOrbit S t D C
  { o with frame := { o.frame with trace := unitData o.frame.trace o.frame.cut, cut := o.unitPrefix } }

theorem sample_of_paired_polynomials (i u K : PTm 1) (c v : ZT 1)
    (orbit : Γ ⊢[PRAAx] w.orbitData S t D)
    (hi : Γ ⊢[PRAAx] lt i w.profile.degree)
    (conj : Γ ⊢[PRAAx] certified w.profile.generator C w.profile.degree i)
    (hd : Γ ⊢[PRAAx] le one K) :
    let r := w.selectedRank S t D
    let o := w.pairedOrbit S t D C
    let a := ((w.pairedUnitOrbit S t D C).withBasis S t D).frame
    let A := unitArch c v
    let z := rates A K a.trace.columns
    let b := margins A K a.trace.columns o.fillingCap
    (Γ ⊢[PRAAx] le one r ⋏ le r w.profile.columns) →
    (Γ ⊢[PRAAx] fieldInput w.profile w.frame.cut r) →
    (Γ ⊢[PRAAx] coefficientRank a.trace a.cut r) →
    (Γ ⊢[PRAAx] le (grid a.trace a.cut r z b) u) →
    (Γ ⊢[PRAAx] o.polynomialSides S t D u K v (o.responseRate S t D K c)) →
    (Γ ⊢[PRAAx] sampleColumn a.trace a.cut r K A b u) := by
  intro r o a A z b rank field test fit poly
  have hx := w.support_positive S t D orbit rank.andE₁
  have ha := source_of_field w.profile w.frame.cut r field
  have filling := o.filling_cap (Γ := Γ)
  have dim := coefficient_dimensions a.trace a.cut r o.fillingCap ha hx rank filling test
  have rows := dim.andE₁.andE₁
  have classes := dim.andE₁.andE₂
  have checked := w.paired_full S t D C r rfl z b i hi dim.andE₂.andE₁ rows classes
    orbit rank field filling conj test
  have initial := o.initial_of_computed S t D u K c v hd orbit rank classes dim.andE₂.andE₂ poly
  have sides := o.sides_of_initial S t D u K c v hd rank.andE₁ initial
  have shape := o.checks_of_twist_sides S t D u K o.fillingCap (o.response S t D K c)
    (o.peakMass S t D) c v rows rank.andE₂ sides
  have ht := unit_estimates (o.twistBasis S t D) o.frame.cut (o.twistSegment S t D) r u
    K o.fillingCap c v ha.andE₁ hd shape
  exact .andI checked.andE₁ (.andI rows (.andI classes (.andI hx
    (.andI checked.andE₂ (.andI fit ht)))))

#print axioms sample_of_paired_polynomials

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex.OrbitWitness
