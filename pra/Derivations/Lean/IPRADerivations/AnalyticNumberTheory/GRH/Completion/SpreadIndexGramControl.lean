import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleGramFloor
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexUniformCaps

/-! # Pricing the inverse before reading the selected reference table

The supplied lower bound is tested on the Gram determinant of the
right table. It suffices for both independence and the inverse-height
bound at the actual selected mesh. Only the conjugate table needs a
separate comparison with that reference. -/

set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex

open_ipra
open LeanProofs.IPRA.Analysis
open PrimeRemainderPairedSourceConfiguration (Inputs)
open RationalIndependentColumns (rank_dimensions)
open TerminalLatticeSample (admissible advanceGrid advanceHeight comparisonAt compile discrepancy fieldInput
  frame_of_gram gramFloor independentAt precisionFor source_of_field)
open private OrbitWitness.selectedParam from
  IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexWitness

def OrbitFrame.gramControl (e : OrbitFrame) (r U : PTm 1) :=
  le (advanceHeight e.trace e.cut e.margin.filling U) e.V ⋏
    gramFloor e.trace e.cut r e.u e.i U ⋏
    discrepancy (compile e.trace e.cut r e.u) r e.i e.J
      (precisionFor e.trace e.cut e.margin.filling e.J e.V)

namespace RegularWitness

variable {Γ : List (Fm PTm 1)} (w : RegularWitness) (S : Inputs) (t D K U : PTm 1)

def quotedSelection :=
  let v := w.uniformQuote S t D K
  (v.uniformRatios S t D).selected S t D

/-- The ratios and basis determine the coefficient pool before the
choice of a logarithm precision or a sampling mesh. -/
def gramHeight :=
  let a := (w.uniformRatios S t D).orbit.withBasis S t D
  let f := w.frame.trace
  advanceHeight a.frame.trace a.frame.cut (TerminalReferenceGram.budget f.filling f.rows f.coordinates) U

def withGramHeight : RegularWitness :=
  { w with frame := { w.frame with V := w.gramHeight S t D U } }

theorem height_installed :
    let e := ((w.withGramHeight S t D U).quotedSelection S t D K).frame
    e.V = advanceHeight e.trace e.cut e.margin.filling U := by
  intro e
  simp only [e,quotedSelection,withGramHeight,gramHeight,uniformQuote,uniformRatios,selected,prepared,
    OrbitWitness.withBasis,OrbitWitness.profile,orbit,computedRatios,withRatios,
    OrbitWitness.withRatios,OrbitWitness.selectedBasis,OrbitWitness.selectedRank,
    OrbitWitness.scheduledSteps,OrbitWitness.selectedParam,OrbitWitness.auxiliaryNumerator,
    OrbitWitness.uniformNumerator,OrbitWitness.basisAllowance,OrbitWitness.readerPrice,
    OrbitWitness.horizon,OrbitWitness.unitDenominator,TerminalLatticeSample.signedRadii]

theorem frame_of_floor
    (hq : Γ ⊢[PRAAx] le two w.projection.span.q) (hp : Γ ⊢[PRAAx] le two w.projection.span.p)
    (ranks : Γ ⊢[PRAAx] le one (w.orbit.selectedRank S t D) ⋏
      le (w.orbit.selectedRank S t D) w.orbit.frame.trace.columns)
    (field : Γ ⊢[PRAAx] fieldInput w.orbit.profile w.orbit.frame.cut (w.orbit.selectedRank S t D)) :
    let a := w.quotedSelection S t D K
    let e := a.frame
    let r := a.selectedRank S t D
    (Γ ⊢[PRAAx] lt e.i e.trace.degree) →
    (Γ ⊢[PRAAx] e.gramControl r U) →
    (Γ ⊢[PRAAx] independentAt e.trace e.cut r e.u e.i ⋏
      comparisonAt e.trace e.cut r e.margin.filling e.J e.V e.u e.i) := by
  intro a e r hi test
  let p := w.projection
  ipra_rcases p.span.laws hq hp as ⟨_,gs,gp,_⟩
  have fit := (rank_dimensions p.maps.projector p.span.target gs gp).andE₁
  have cols := le_trans ranks.andE₁ ranks.andE₂
  have ha := source_of_field _ _ _ field
  have ready : Γ ⊢[PRAAx] admissible e.trace := by
    simpa only [a,e,quotedSelection,uniformQuote,uniformRatios,selected,prepared,
      OrbitWitness.withBasis,OrbitWitness.profile,TerminalTraceGram.Data.withBasis,
      orbit,computedRatios,withRatios,OrbitWitness.withRatios,TerminalLatticeSample.ratioData,
      admissible] using ha
  have selectedRank : r = w.orbit.selectedRank S t D := by
    simp only [r,a,quotedSelection,uniformQuote,uniformRatios,selected,prepared,OrbitWitness.withBasis,
      OrbitWitness.profile,TerminalTraceGram.Data.withBasis,orbit,computedRatios,withRatios,
      OrbitWitness.withRatios,TerminalLatticeSample.ratioData,OrbitWitness.selectedRank,
      OrbitWitness.scheduledSteps,OrbitWitness.selectedParam]
  have upper : Γ ⊢[PRAAx] le r e.trace.columns := selectedRank.symm ▸ ranks.andE₂
  have mesh : Γ ⊢[PRAAx] le (advanceGrid e.trace e.cut e.margin.filling e.J e.V) e.u :=
    le_add_left _ _
  have f := frame_of_gram e.trace e.cut r e.margin.filling e.J e.V e.u e.i U ready cols
    (le_trans cols fit) upper (w.uniform_filling S t D K) hi mesh test.andE₁ test.andE₂.andE₁
  exact .andI f.andE₁ (.andI f.andE₂ test.andE₂.andE₂)

#print axioms height_installed
#print axioms frame_of_floor

end RegularWitness

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex
