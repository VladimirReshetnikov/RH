import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexMirrorCertified
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexMirrorOriginal

/-! # One calibrated image for the entire selected frame

Double the original list with polynomial partners before computing either
ratio. The two added blocks are exchanged, and all subsequent addresses
are fixed. Only the original reference needs a determinant lower bound. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 21000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex.RegularWitness

open_ipra
open LeanProofs.IPRA.Analysis
open PrimeRemainderPairedSourceConfiguration (Inputs)
open TerminalLatticeSample (comparisonAt fieldInput gramFloor independentAt paired_positive source_of_field)
open TerminalLatticeSample.Pairing (dictionary expanded certified certified_prefix requiredMesh)
open private OrbitWitness.selectedParam from
  IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexWitness

variable {Γ : List (Fm PTm 1)} (w : RegularWitness) (S : Inputs) (t D K U C : PTm 1)

def withPartners : RegularWitness :=
  let a := w.frame.trace
  { w with frame := { w.frame with cut := expanded a.generator C w.frame.cut a.degree } }

def calibrated := (w.withPartners C).withPrefix S t D U (dictionary w.frame.cut)

def partnerMesh (L C : PTm 1) (e : OrbitFrame) :=
  requiredMesh e.trace.generator C L e.trace.degree (partnerPrecision e)

def calibratedChecks :=
  let b := (w.calibrated S t D U C).quotedSelection S t D K
  let e := b.frame
  let a := e.trace
  le one a.rows ⋏ le one a.coordinates ⋏ lt e.i a.degree ⋏
    gramFloor a e.cut (b.selectedRank S t D) e.u e.i U ⋏
    certified a.generator C a.degree e.i ⋏ le (partnerMesh w.frame.cut C e) e.u

theorem prefix_of_calibration
    (rank : Γ ⊢[PRAAx] TerminalEulerRank.test w.frame.trace.generator w.frame.trace.degree)
    (checks : Γ ⊢[PRAAx] w.calibratedChecks S t D K U C) :
    Γ ⊢[PRAAx] (w.withPartners C).prefixChecks S t D K U (dictionary w.frame.cut) := by
  let b := (w.calibrated S t D U C).quotedSelection S t D K
  let e := b.frame
  have hR : Γ ⊢[PRAAx] le one (partnerPrecision e) :=
    paired_positive _ _ _ _ (le_trans (Common.one_le_succ _) (le_add_right _ _))
  have same : e.trace.generator = w.frame.trace.generator ∧
      e.trace.degree = w.frame.trace.degree := by
    simp only [e,b,calibrated,withPrefix,withMirror,mirrorSeed,withPartners,withGramHeight,
      quotedSelection,uniformQuote,uniformRatios,selected,prepared,OrbitWitness.withBasis,
      OrbitWitness.profile,TerminalTraceGram.Data.withBasis,orbit,computedRatios,withRatios,
      OrbitWitness.withRatios,TerminalLatticeSample.ratioData]
    exact ⟨trivial,trivial⟩
  have shape : (w.withPartners C).frame.cut =
      expanded e.trace.generator C w.frame.cut e.trace.degree := by
    rw [same.1,same.2]
    rfl
  dsimp only [calibratedChecks] at checks
  ipra_rcases checks as ⟨hb,hn,hi,floor,cert,mesh⟩
  have rank' : Γ ⊢[PRAAx] TerminalEulerRank.test e.trace.generator e.trace.degree := by
    rw [same.1,same.2]
    exact rank
  have p := certified_prefix (F := e.trace.generator) (C := C) (L := w.frame.cut)
    (m := e.trace.degree) (u := e.u) (i := e.i) hi rank' hR mesh cert (.eqRefl _)
  rw [← shape] at p
  exact .andI hb (.andI hn (.andI hi (.andI floor p)))

theorem frame_of_calibration
    (hq : Γ ⊢[PRAAx] le two w.projection.span.q) (hp : Γ ⊢[PRAAx] le two w.projection.span.p)
    (ranks : Γ ⊢[PRAAx] le one (w.orbit.selectedRank S t D) ⋏
      le (w.orbit.selectedRank S t D) w.orbit.frame.trace.columns)
    (field : Γ ⊢[PRAAx] fieldInput w.orbit.profile w.orbit.frame.cut (w.orbit.selectedRank S t D))
    (checks : Γ ⊢[PRAAx] w.calibratedChecks S t D K U C) :
    let b := (w.calibrated S t D U C).quotedSelection S t D K
    let e := b.frame
    let r := b.selectedRank S t D
    Γ ⊢[PRAAx] independentAt e.trace e.cut r e.u e.i ⋏
      comparisonAt e.trace e.cut r e.margin.filling e.J e.V e.u e.i := by
  let z := w.withPartners C
  have test := w.prefix_of_calibration S t D K U C (source_of_field _ _ _ field).andE₂.andE₂ checks
  have ranks' : Γ ⊢[PRAAx] le one (z.orbit.selectedRank S t D) ⋏
      le (z.orbit.selectedRank S t D) z.orbit.frame.trace.columns := by
    simpa only [z,withPartners,orbit,OrbitWitness.selectedRank,OrbitWitness.scheduledSteps,
      OrbitWitness.selectedParam] using ranks
  have field' : Γ ⊢[PRAAx] fieldInput z.orbit.profile z.orbit.frame.cut (z.orbit.selectedRank S t D) := by
    simpa only [z,withPartners,orbit,OrbitWitness.profile,fieldInput,TerminalLatticeSample.fixed,
      TerminalCorrectedGram.Data.fieldTest,TerminalCorrectedGram.Data.F,OrbitWitness.selectedRank,
      OrbitWitness.scheduledSteps,OrbitWitness.selectedParam] using field
  exact z.frame_of_prefix S t D K U (dictionary w.frame.cut) hq hp ranks' field' test

#print axioms prefix_of_calibration
#print axioms frame_of_calibration

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex.RegularWitness
