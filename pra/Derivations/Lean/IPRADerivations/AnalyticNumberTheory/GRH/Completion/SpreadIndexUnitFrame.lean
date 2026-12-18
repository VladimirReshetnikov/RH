import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalGreedyFullRank
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexUnitRank
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexUnitCut

/-! Install the coordinate dictionary and the unit packets without
changing the greedy selection. The two scalar corrections are appended
before the rational basis is installed. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 42000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex.RegularWitness

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (identity)
open LeanProofs.IPRA.Foundations.SequenceComposition (length stores stores_right)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open RationalAddressMap (indexPool decoderList)
open RationalConstantMatrix (segment)
open RationalFullRankSolver (fullColumns)
open RationalIndependentColumns (greedy_full)
open RationalMatrixAlgebra (identityMat)
open TerminalLatticeSample (referenceAt unitList unitPackets unitTable)
open private OrbitWitness.selectedParam from
  IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexWitness

variable {Γ : List (Fm PTm 1)} (w : RegularWitness) (S : Inputs) (t D : PTm 1)

def unitFrame : RegularWitness :=
  let X := w.orbit.maps.target
  let v := w.orbit.frame.trace.columns
  let a := { w.frame.trace with
    classes := X+v, rows := one, coordinates := one, group := one
    filling := identityMat one, original := unitPackets X v }
  { w with frame := { w.frame with trace := a, cut := unitList } }

def padded := w.unitFrame.decoded S t D

def unitPrebasis :=
  let a := w.padded S t D
  ((a.withLinearField.mirrorSeed S t D (a.linearMap S t D)).uniformRatios S t D).orbit

theorem unit_orbit :
    w.unitFrame.orbit.orbitData S t D = w.orbit.orbitData S t D := by
  simp only [unitFrame,orbit,OrbitWitness.orbitData,OrbitWitness.basicData,
    OrbitWitness.sourceShape,OrbitWitness.matrixData]

theorem selected_full (h : Γ ⊢[PRAAx] w.orbit.orbitData S t D) :
    Γ ⊢[PRAAx] fullColumns (w.orbit.selectedBasis S t D) w.orbit.maps.target
      (w.orbit.selectedRank S t D) := by
  have data := h.andE₁.andE₂.andE₂
  exact greedy_full _ _ _ _ _ _ _ data.andE₁ data.andE₂.andE₁

theorem unit_stored :
    let a := (w.padded S t D).linearBasis S t D
    let o := length (w.unitPrebasis S t D).frame.cut
    Γ ⊢[PRAAx] stores a.frame.cut o (segment (w.orbit.selectedBasis S t D)
      w.orbit.maps.target (w.orbit.selectedRank S t D) (pred one)) := by
  intro a o
  simp only [a,o,unitPrebasis,padded,linearBasis,withLinearField,mirrorSeed,uniformRatios,
    computedRatios,withRatios,orbit,OrbitWitness.withRatios,OrbitWitness.withBasis,OrbitWitness.profile,
    OrbitWitness.selectedRank,OrbitWitness.scheduledSteps,OrbitWitness.selectedParam,
    OrbitWitness.selectedBasis,TerminalTraceGram.Data.withBasis,TerminalLatticeSample.ratioData,
    TerminalLatticeSample.linearField,decoded,withBoundedAddresses,withDecoder,unitFrame,TerminalTraceGram.Data.basisCut]
  exact stores_right _ _

theorem unit_layout :
    let a := (w.padded S t D).linearBasis S t D
    let e := a.frame
    let r := w.orbit.selectedRank S t D
    let X := w.orbit.maps.target
    let v := w.orbit.frame.trace.columns
    let k := length (decoderList w.unitFrame.frame.cut)
    let o := length (w.unitPrebasis S t D).frame.cut
    e.trace.rows = one ∧ e.trace.coordinates = one ∧ e.trace.classes = X+v ∧
      e.trace.columns = v ∧ a.selectedRank S t D = r ∧
      referenceAt e.trace e.cut r zero zero =
        unitTable (TerminalLatticeSample.pool e.trace.generator one e.cut zero) (indexPool k) (identity k) X v r o := by
  intro a e r X v k o
  simp only [a,e,r,X,v,k,o,unitPrebasis,padded,linearBasis,withLinearField,mirrorSeed,uniformRatios,
    computedRatios,withRatios,orbit,OrbitWitness.withRatios,OrbitWitness.withBasis,OrbitWitness.profile,
    OrbitWitness.selectedRank,OrbitWitness.scheduledSteps,OrbitWitness.selectedParam,
    OrbitWitness.selectedBasis,TerminalTraceGram.Data.withBasis,TerminalLatticeSample.ratioData,
    TerminalLatticeSample.linearField,decoded,withBoundedAddresses,withDecoder,unitFrame,referenceAt,TerminalLatticeSample.rightAt,
    TerminalLatticeSample.compile,TerminalLatticeSample.tableAt,TerminalLatticeSample.boundedPackets,
    unitTable,TerminalLatticeSample.packetsAt,and_self]

#print axioms unit_orbit
#print axioms selected_full
#print axioms unit_stored
#print axioms unit_layout

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex.RegularWitness
