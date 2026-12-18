import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexMirrorReserve
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSamplePairSelector

/-! # Reflected frames from separated generator images

Choose the conjugating endomorphism by testing a list on a common
observation mesh. Its index and the final sampling precision are both
computed before forming the selected frame. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 25000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex.RegularWitness

open_ipra
open LeanProofs.IPRA.Analysis
open PrimeRemainderPairedSourceConfiguration (Inputs)
open TerminalLatticeSample (comparisonAt fieldInput gramFloor independentAt paired_positive source_of_field)
open TerminalLatticeSample.Pairing (choose dictionary observed_prefix)
open private OrbitWitness.selectedParam from
  IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexWitness

variable {Γ : List (Fm PTm 1)} (w : RegularWitness) (S : Inputs) (t D K U A Q : PTm 1)

def splitImage := choose w.frame.trace.generator A w.frame.trace.degree Q w.frame.i

def splitFrame := w.reflected S t D K U (w.splitImage A Q)

def splitChecks :=
  let b := (w.splitFrame S t D K U A Q).quotedSelection S t D K
  let e := b.frame
  let a := e.trace
  le one a.rows ⋏ le one a.coordinates ⋏ lt w.frame.i w.frame.trace.degree ⋏
    gramFloor a e.cut (b.selectedRank S t D) e.u e.i U ⋏
    TerminalLatticeSample.Pairing.split w.frame.trace.generator A w.frame.trace.degree Q w.frame.i

theorem prefix_of_split
    (rank : Γ ⊢[PRAAx] TerminalEulerRank.test w.frame.trace.generator w.frame.trace.degree)
    (checks : Γ ⊢[PRAAx] w.splitChecks S t D K U A Q) :
    let C := w.splitImage A Q
    let z := (w.reserved S t D K U C).withPartners C
    Γ ⊢[PRAAx] z.prefixChecks S t D K U (dictionary w.frame.cut) := by
  intro C z
  let e := ((w.splitFrame S t D K U A Q).quotedSelection S t D K).frame
  dsimp only [splitChecks] at checks
  ipra_rcases checks as ⟨hb,hn,hi,floor,h⟩
  have image := TerminalLatticeSample.Pairing.selected _ _ _ _ _ hi rank h
  have hR : Γ ⊢[PRAAx] le one (partnerPrecision e) :=
    paired_positive _ _ _ _ (le_trans (Common.one_le_succ _) (le_add_right _ _))
  have same : e.trace.generator = w.frame.trace.generator ∧
      e.trace.degree = w.frame.trace.degree ∧ e.i = w.frame.i := by
    simp only [e,splitFrame,reflected,reserved,calibrated,withPrefix,withMirror,mirrorSeed,
      withPartners,withGramHeight,quotedSelection,uniformQuote,uniformRatios,selected,prepared,
      OrbitWitness.withBasis,OrbitWitness.profile,TerminalTraceGram.Data.withBasis,orbit,
      computedRatios,withRatios,OrbitWitness.withRatios,TerminalLatticeSample.ratioData]
    exact ⟨trivial,trivial,trivial⟩
  have paid : Γ ⊢[PRAAx] le (partnerMesh w.frame.cut C e) e.u :=
    w.reserve_paid S t D K U C
  unfold partnerMesh at paid
  rw [same.1,same.2.1] at paid
  have p := observed_prefix (A := z.frame.cut) hi rank hR paid image (.eqRefl _)
  rw [← same.1,← same.2.1,← same.2.2] at p
  have label : Γ ⊢[PRAAx] lt e.i e.trace.degree := by
    rw [same.2.1,same.2.2]
    exact hi
  exact .andI hb (.andI hn (.andI label (.andI floor p)))

theorem frame_of_split
    (hq : Γ ⊢[PRAAx] le two w.projection.span.q) (hp : Γ ⊢[PRAAx] le two w.projection.span.p)
    (ranks : Γ ⊢[PRAAx] le one (w.orbit.selectedRank S t D) ⋏
      le (w.orbit.selectedRank S t D) w.orbit.frame.trace.columns)
    (field : Γ ⊢[PRAAx] fieldInput w.orbit.profile w.orbit.frame.cut (w.orbit.selectedRank S t D))
    (checks : Γ ⊢[PRAAx] w.splitChecks S t D K U A Q) :
    let b := (w.splitFrame S t D K U A Q).quotedSelection S t D K
    let e := b.frame
    let r := b.selectedRank S t D
    Γ ⊢[PRAAx] independentAt e.trace e.cut r e.u e.i ⋏
      comparisonAt e.trace e.cut r e.margin.filling e.J e.V e.u e.i := by
  let C := w.splitImage A Q
  let z := (w.reserved S t D K U C).withPartners C
  have test := w.prefix_of_split S t D K U A Q (source_of_field _ _ _ field).andE₂.andE₂ checks
  have ranks' : Γ ⊢[PRAAx] le one (z.orbit.selectedRank S t D) ⋏
      le (z.orbit.selectedRank S t D) z.orbit.frame.trace.columns := by
    simpa only [z,withPartners,reserved,orbit,OrbitWitness.selectedRank,OrbitWitness.scheduledSteps,
      OrbitWitness.selectedParam] using ranks
  have field' : Γ ⊢[PRAAx] fieldInput z.orbit.profile z.orbit.frame.cut (z.orbit.selectedRank S t D) := by
    simpa only [z,withPartners,reserved,orbit,OrbitWitness.profile,fieldInput,TerminalLatticeSample.fixed,
      TerminalCorrectedGram.Data.fieldTest,TerminalCorrectedGram.Data.F,OrbitWitness.selectedRank,
      OrbitWitness.scheduledSteps,OrbitWitness.selectedParam] using field
  exact z.frame_of_prefix S t D K U (dictionary w.frame.cut) hq hp ranks' field' test

#print axioms prefix_of_split
#print axioms frame_of_split

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex.RegularWitness
