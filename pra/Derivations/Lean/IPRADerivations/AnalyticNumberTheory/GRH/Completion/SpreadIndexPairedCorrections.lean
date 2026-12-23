import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexPairedGrid
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleDimensions
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalReferenceGramLiteral

/-! # Conjugation at one label with independent scalar corrections

Keep both correction addresses while appending the conjugate library and
the unit used by the comparison grid. The determinant floor only reads
the two polynomial blocks. Its proof applies to the corrected table
before the observation mesh for the upper bound has been chosen. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 48000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex.OrbitWitness

open_ipra
open PrimeRemainderPairedSourceConfiguration (Inputs)
open TerminalLatticeSample.Pairing (certified)
open TerminalLatticeSample (admissible coefficient_dimensions coefficientRank
  fieldInput fixed floorTest floor_at_right frameChecks gammaIndex liveEntries ranks_of_floor source_of_field
  unitArch unitData unitLoss volumeIndex withUnitEntry)
open TerminalRateAccount (margins rates)
open TerminalReferenceGram (budget filling_bound)

variable {Γ : List (Fm PTm 1)} (w : OrbitWitness) (S : Inputs) (t D C : PTm 1)

def pairedCorrections : OrbitWitness :=
  let o := w.pairedOrbit S t D C
  { o with frame := { o.frame with cut := o.unitPrefix } }

private theorem restore_entries (a : TerminalTraceGram.Data 1) (N L r H S u : PTm 1)
    (field : Γ ⊢[PRAAx] fieldInput (unitData a N) L r)
    (floor : Γ ⊢[PRAAx] floorTest (fixed (unitData a N) L r) H S u)
    (live : Γ ⊢[PRAAx] liveEntries a L r (gammaIndex a L) (volumeIndex a L)) :
    Γ ⊢[PRAAx] admissible a ⋏ (fixed a L r).full r :=
  ranks_of_floor a L r H S u _ _ (.andI field (.andI floor live))

theorem full_of_corrected_pair (i : PTm 1)
    (orbit : Γ ⊢[PRAAx] w.orbitData S t D)
    (hi : Γ ⊢[PRAAx] lt i w.profile.degree)
    (conj : Γ ⊢[PRAAx] certified w.profile.generator C w.profile.degree i) :
    let r := w.selectedRank S t D
    let e := ((w.pairedCorrections S t D C).withBasis S t D).frame
    (Γ ⊢[PRAAx] le one r ⋏ le r w.profile.columns) →
    (Γ ⊢[PRAAx] fieldInput w.profile w.frame.cut r) →
    (Γ ⊢[PRAAx] coefficientRank e.trace e.cut r) →
    (Γ ⊢[PRAAx] liveEntries e.trace e.cut r (gammaIndex e.trace e.cut) (volumeIndex e.trace e.cut)) →
    (Γ ⊢[PRAAx] admissible e.trace ⋏ (fixed e.trace e.cut r).full r) := by
  intro r e rank field test live
  let o := w.pairedOrbit S t D C
  let F := o.twistBasis S t D
  let a := unitData F o.frame.cut
  let L := withUnitEntry F o.frame.cut (o.twistSegment S t D)
  let K := budget a.filling a.rows a.coordinates
  let A := unitArch (ZT.ofNat zero) (ZT.ofNat zero)
  let z := rates A one a.columns
  let b := margins A one a.columns K
  have fill := filling_bound (Γ := Γ) a.filling a.rows a.coordinates
  have hx := w.support_positive S t D orbit rank.andE₁
  have ha := source_of_field w.profile w.frame.cut r field
  have dim := coefficient_dimensions a L r K ha hx rank fill test
  have h := w.paired_grid S t D C r rfl z b i hi dim.andE₂.andE₁ dim.andE₁.andE₁
    dim.andE₁.andE₂ orbit rank field fill conj test
  have frame := h.2.2
  unfold frameChecks at frame
  ipra_rcases frame as ⟨label,late,independent,close⟩
  have low := floor_at_right a L r K (unitLoss w.profile b) _ _ i ha
    dim.andE₁.andE₁ hx rank.andE₂ fill label late independent close
  exact restore_entries F o.frame.cut L r _ _ _ h.1 low live

#print axioms full_of_corrected_pair

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex.OrbitWitness
