import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexOriginSide

/-! # A single reference bound for a rational frame

The degree-one reflection fixes the whole compiled table. Use its sole
original label for both sides of the determinant comparison. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open_ipra
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (identity)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open TerminalTraceGram (Data)

variable {Γ : List (Fm PTm 1)}

namespace TerminalLatticeSample

theorem identity_compile (a : Data 1) (L j o u T : PTm 1)
    (size : Γ ⊢[PRAAx] length L ≐ T) (hr : Γ ⊢[PRAAx] le j a.columns) :
    let b := mirrorTrace a j (identity (succ T)) T
    let c := compile (b.withBasis j o) L j u
    Γ ⊢[PRAAx] c.conjugate ≐ c.original := by
  have sz : Γ ⊢[PRAAx] fstT (pool a.generator a.degree L u) ≐ T :=
    (fst_pair _ _).eqTrans size
  exact identity_packets a.original a.classes a.coordinates a.group a.support o sz hr

#print axioms identity_compile

end TerminalLatticeSample

namespace SpreadRamifiedIndex.RegularWitness

open TerminalLatticeSample (compile identity_compile origin originTests origin_of_basis sides_of_origin)
open private OrbitWitness.selectedParam from
  IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexWitness

variable (w : RegularWitness) (S : Inputs) (t D K U R W : PTm 1)

def linearSide :=
  let a := (w.linearFrame S t D U).quotedSelection S t D K
  let e := a.frame
  let r := a.selectedRank S t D
  origin (compile e.trace e.cut r e.u) r e.margin

def linearPacketTests :=
  let z := w.linearFrame S t D U
  let a := z.beforeBasis S t D K
  let b := z.quotedSelection S t D K
  let e := b.frame
  originTests a.profile e.cut (b.selectedRank S t D) (a.selectedBasis S t D) e.u R W e.margin

private theorem initial_layout :
    let z := w.linearFrame S t D U
    let a := z.beforeBasis S t D K
    let b := z.quotedSelection S t D K
    let e := b.frame
    let r := b.selectedRank S t D
    a.profile.degree = one ∧ a.profile.rows = w.frame.trace.rows ∧
    a.profile.columns = w.orbit.frame.trace.columns ∧ r = w.orbit.selectedRank S t D ∧
    e.trace = a.profile.withBasis r (length a.frame.cut) := by
  intro z a b e r
  simp only [e,a,b,r,z,beforeBasis,linearFrame,withLinearField,TerminalLatticeSample.linearField,
    withMirror,mirrorSeed,quotedSelection,withGramHeight,uniformQuote,uniformRatios,selected,prepared,
    computedRatios,withRatios,orbit,OrbitWitness.withBasis,OrbitWitness.profile,OrbitWitness.withRatios,
    OrbitWitness.selectedRank,OrbitWitness.scheduledSteps,OrbitWitness.selectedParam,Data.withBasis,
    TerminalLatticeSample.ratioData,TerminalLatticeSample.signedRadii]
  exact ⟨trivial,trivial,trivial,trivial,trivial⟩

theorem linear_packets (hr : Γ ⊢[PRAAx] le (w.orbit.selectedRank S t D) w.orbit.frame.trace.columns) :
    let b := (w.linearFrame S t D U).quotedSelection S t D K
    let e := b.frame
    let c := compile e.trace e.cut (b.selectedRank S t D) e.u
    Γ ⊢[PRAAx] c.conjugate ≐ c.original := by
  let z := w.linearFrame S t D U
  let a := z.beforeBasis S t D K
  intro b e c
  let r := b.selectedRank S t D
  have ini := w.initial_layout S t D K U
  have rank : Γ ⊢[PRAAx] le r a.profile.columns := by
    rw [← ini.2.2.2.1,← ini.2.2.1] at hr
    exact hr
  have dict : w.linearMap S t D = identity (succ (z.mirrorSize S t D)) := by
    simp only [z,linearMap,linearFrame,withLinearField,TerminalLatticeSample.linearField,
      withMirror,mirrorSeed,withGramHeight,orbit,mirrorSize,OrbitWitness.profile,
      OrbitWitness.selectedRank,OrbitWitness.scheduledSteps,OrbitWitness.selectedParam]
  have layout : e.trace =
      (TerminalLatticeSample.mirrorTrace a.profile r (w.linearMap S t D) (z.mirrorSize S t D)).withBasis
        r (length a.frame.cut) := (w.withLinearField.mirror_layout S t D K U (w.linearMap S t D)).1
  rw [dict] at layout
  change Γ ⊢[PRAAx] (compile e.trace e.cut r e.u).conjugate ≐ (compile e.trace e.cut r e.u).original
  rw [layout]
  exact identity_compile a.profile e.cut r (length a.frame.cut) e.u
    (z.mirrorSize S t D) (z.mirror_size S t D K) rank

theorem linear_side_of_tests
    (hb : Γ ⊢[PRAAx] le one w.frame.trace.rows)
    (hr : Γ ⊢[PRAAx] le (w.orbit.selectedRank S t D) w.orbit.frame.trace.columns)
    (h : Γ ⊢[PRAAx] w.linearPacketTests S t D K U R W) :
    Γ ⊢[PRAAx] w.linearSide S t D K U := by
  let z := w.linearFrame S t D U
  let a := z.beforeBasis S t D K
  let b := z.quotedSelection S t D K
  let e := b.frame
  let r := b.selectedRank S t D
  have ini := w.initial_layout S t D K U
  have rank : Γ ⊢[PRAAx] le r a.profile.columns := by
    rw [← ini.2.2.2.1,← ini.2.2.1] at hr
    exact hr
  have rows : Γ ⊢[PRAAx] le one a.profile.rows := by
    rw [ini.2.1]
    exact hb
  change Γ ⊢[PRAAx] origin (compile e.trace e.cut r e.u) r e.margin
  rw [ini.2.2.2.2]
  exact origin_of_basis a.profile e.cut r (length a.frame.cut) (a.selectedBasis S t D) e.u R W
    e.margin ini.1 rows rank (z.mirror_stored S t D K) h

theorem linear_sides (hr : Γ ⊢[PRAAx] le (w.orbit.selectedRank S t D) w.orbit.frame.trace.columns)
    (h : Γ ⊢[PRAAx] w.linearSide S t D K U) :
    Γ ⊢[PRAAx] (w.linearFrame S t D U).quoteSides S t D K := by
  let b := (w.linearFrame S t D U).quotedSelection S t D K
  let e := b.frame
  let r := b.selectedRank S t D
  have ini := w.initial_layout S t D K U
  have degree : e.trace.degree = one := by
    rw [ini.2.2.2.2]
    exact ini.1
  exact sides_of_origin (compile e.trace e.cut r e.u) r e.margin degree
    (w.linear_packets S t D K U hr) h

#print axioms linear_packets
#print axioms linear_side_of_tests
#print axioms linear_sides

end SpreadRamifiedIndex.RegularWitness

end LeanProofs.IPRA.AnalyticNumberTheory.GRH
