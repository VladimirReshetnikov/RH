import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexMirrorFrame

/-! # The Gram and scalar tests on the mirrored witness

Check the Gram determinant only for the original filled table. Scalar
distances at the chosen embedding then suffice for the entire second
table, with the same addresses used in the prime tests. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 22500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex.RegularWitness

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length stores)
open RationalConstantMatrix (segment)
open TerminalGeneratorFilling (filling)
open TerminalTraceGram (Data)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open RationalIndependentColumns (rank_dimensions)
open TerminalLatticeSample (advanceHeight mirrorTrace comparisonAt fieldInput gramFloor gridPartners independentAt
  mirror_discrepancy precisionFor source_of_field)

open private OrbitWitness.selectedParam from
  IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexWitness

variable {Γ : List (Fm PTm 1)} (w : RegularWitness) (S : Inputs) (t D K U C : PTm 1)

def mirrorChecks :=
  let z := w.withMirror S t D U C
  let b := z.quotedSelection S t D K
  let e := b.frame
  let r := b.selectedRank S t D
  le one e.trace.rows ⋏ le one e.trace.coordinates ⋏ lt e.i e.trace.degree ⋏
    gramFloor e.trace e.cut r e.u e.i U ⋏ gridPartners e.trace e.cut e.u e.i C
      (precisionFor e.trace e.cut e.margin.filling e.J e.V)

private theorem control (a : Data 1) (e : OrbitFrame) (r o U C T Y : PTm 1)
    (layout : e.trace = (mirrorTrace a r C T).withBasis r o ∧
      e.J = a.coordinates * (e.margin.filling * one))
    (height : e.V = advanceHeight e.trace e.cut e.margin.filling U)
    (size : Γ ⊢[PRAAx] length e.cut ≐ T)
    (stored : Γ ⊢[PRAAx] stores e.cut o (segment Y a.support r (pred a.degree)))
    (fill : Γ ⊢[PRAAx] filling e.trace.filling e.trace.rows e.trace.coordinates e.margin.filling)
    (hr : Γ ⊢[PRAAx] le r e.trace.columns) (hx : Γ ⊢[PRAAx] le one e.trace.support)
    (rank : Γ ⊢[PRAAx] TerminalEulerRank.test e.trace.generator e.trace.degree)
    (hb : Γ ⊢[PRAAx] le one e.trace.rows) (hn : Γ ⊢[PRAAx] le one e.trace.coordinates)
    (hi : Γ ⊢[PRAAx] lt e.i e.trace.degree) (floor : Γ ⊢[PRAAx] gramFloor e.trace e.cut r e.u e.i U)
    (p : Γ ⊢[PRAAx] gridPartners e.trace e.cut e.u e.i C
      (precisionFor e.trace e.cut e.margin.filling e.J e.V)) :
    Γ ⊢[PRAAx] e.gramControl r U := by
  let R := precisionFor e.trace e.cut e.margin.filling e.J e.V
  have hR : Γ ⊢[PRAAx] le one R := le_trans (Common.one_le_succ _) (le_add_right _ _)
  have paired : Γ ⊢[PRAAx] gridPartners a e.cut e.u e.i C R := by
    change Γ ⊢[PRAAx] gridPartners e.trace e.cut e.u e.i C R at p
    simpa only [gridPartners,layout.1,Data.withBasis,mirrorTrace] using p
  simp only [layout.1,Data.withBasis,mirrorTrace] at hi hr hx hb hn rank fill
  have h := mirror_discrepancy a e.cut r o e.u e.i C T Y e.margin.filling R
    size hi hr hx hb hn rank stored fill paired hR
  rw [← layout.1, ← layout.2] at h
  exact .andI (height ▸ le_refl _) (.andI floor h)

theorem gram_of_mirror (checks : Γ ⊢[PRAAx] w.mirrorChecks S t D K U C) :
    let z := w.withMirror S t D U C
    let b := z.quotedSelection S t D K
    let e := b.frame
    let r := b.selectedRank S t D
    (Γ ⊢[PRAAx] le r e.trace.columns) →
    (Γ ⊢[PRAAx] le one e.trace.support) →
    (Γ ⊢[PRAAx] TerminalEulerRank.test e.trace.generator e.trace.degree) →
    (Γ ⊢[PRAAx] e.gramControl r U) := by
  intro z b e r hr hx rank
  let a := z.beforeBasis S t D K
  dsimp only [mirrorChecks] at checks
  ipra_rcases checks as ⟨hb,hn,hi,floor,p⟩
  exact control a.profile e r (length a.frame.cut) U C (z.mirrorSize S t D) (a.selectedBasis S t D)
    (w.mirror_layout S t D K U C) ((w.mirrorSeed S t D C).height_installed S t D K U)
    (z.mirror_size S t D K) (z.mirror_stored S t D K) (z.uniform_filling S t D K)
    hr hx rank hb hn hi floor p

theorem frame_of_mirror
    (hq : Γ ⊢[PRAAx] le two w.projection.span.q) (hp : Γ ⊢[PRAAx] le two w.projection.span.p)
    (ranks : Γ ⊢[PRAAx] le one (w.orbit.selectedRank S t D) ⋏
      le (w.orbit.selectedRank S t D) w.orbit.frame.trace.columns)
    (field : Γ ⊢[PRAAx] fieldInput w.orbit.profile w.orbit.frame.cut (w.orbit.selectedRank S t D))
    (checks : Γ ⊢[PRAAx] w.mirrorChecks S t D K U C) :
    let z := w.withMirror S t D U C
    let b := z.quotedSelection S t D K
    let e := b.frame
    let r := b.selectedRank S t D
    Γ ⊢[PRAAx] independentAt e.trace e.cut r e.u e.i ⋏
      comparisonAt e.trace e.cut r e.margin.filling e.J e.V e.u e.i := by
  intro z b e r
  have origin := (source_of_field _ _ _ field).andE₂.andE₂
  let p := w.projection
  ipra_rcases p.span.laws hq hp as ⟨_,gs,gp,_⟩
  have fit := (rank_dimensions p.maps.projector p.span.target gs gp).andE₁
  have hx : Γ ⊢[PRAAx] le one p.maps.target := le_trans (le_trans ranks.andE₁ ranks.andE₂) fit
  have ranks' : Γ ⊢[PRAAx] le one (z.orbit.selectedRank S t D) ⋏
      le (z.orbit.selectedRank S t D) z.orbit.frame.trace.columns := by
    simpa only [z,withMirror,mirrorSeed,withGramHeight,orbit,OrbitWitness.selectedRank,
      OrbitWitness.scheduledSteps,OrbitWitness.selectedParam] using ranks
  have field' : Γ ⊢[PRAAx] fieldInput z.orbit.profile z.orbit.frame.cut (z.orbit.selectedRank S t D) := by
    simpa only [z,withMirror,mirrorSeed,withGramHeight,orbit,OrbitWitness.profile,
      fieldInput,TerminalLatticeSample.fixed,TerminalCorrectedGram.Data.fieldTest,
      TerminalCorrectedGram.Data.F,OrbitWitness.selectedRank,OrbitWitness.scheduledSteps,
      OrbitWitness.selectedParam] using field
  have same : r = z.orbit.selectedRank S t D := by
    simp only [r,b,quotedSelection,uniformQuote,uniformRatios,selected,prepared,OrbitWitness.withBasis,
      OrbitWitness.profile,Data.withBasis,orbit,computedRatios,withRatios,OrbitWitness.withRatios,
      TerminalLatticeSample.ratioData,OrbitWitness.selectedRank,OrbitWitness.scheduledSteps,
      OrbitWitness.selectedParam]
  have hr : Γ ⊢[PRAAx] le r e.trace.columns := same.symm ▸ ranks'.andE₂
  have shape : Γ ⊢[PRAAx] le one e.trace.support ⋏
      TerminalEulerRank.test e.trace.generator e.trace.degree := by
    simpa only [e,b,z,p,withMirror,mirrorSeed,withGramHeight,quotedSelection,uniformQuote,
      uniformRatios,selected,prepared,OrbitWitness.withBasis,OrbitWitness.profile,Data.withBasis,
      orbit,computedRatios,withRatios,OrbitWitness.withRatios,TerminalLatticeSample.ratioData]
      using Prf.andI hx origin
  have h := w.gram_of_mirror S t D K U C checks hr shape.andE₁ shape.andE₂
  exact z.frame_of_floor S t D K U hq hp ranks' field' checks.andE₂.andE₂.andE₁ h

#print axioms gram_of_mirror
#print axioms frame_of_mirror

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex.RegularWitness
