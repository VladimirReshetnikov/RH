import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexMirrorControl
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexMirrorSuffix

/-! # A conjugation test on the original coefficient list

Extend the supplied dictionary before constructing the mirrored frame.
Only its entries on the initial list require estimates. The tolerance
still accounts for the full list at the actual mesh. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 22500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex.RegularWitness

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length extendByIdentity)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open TerminalLatticeSample (basis_partners comparisonAt fieldInput gramFloor gridPartners
  independentAt limit paired_positive pairedPrecision partnerDistances precisionFor prefixPartners ratioData)
open TerminalTraceGram (Data)
open private OrbitWitness.selectedParam from
  IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexWitness

variable {Γ : List (Fm PTm 1)} (w : RegularWitness) (S : Inputs) (t D K U C : PTm 1)

def prefixMap := extendByIdentity C (length w.frame.cut) (succ (w.mirrorSize S t D))

def withPrefix := w.withMirror S t D U (w.prefixMap S t D C)

def partnerPrecision (e : OrbitFrame) :=
  let a := e.trace
  pairedPrecision (limit a.generator a.degree e.cut) a.group a.support
    (precisionFor a e.cut e.margin.filling e.J e.V)

def prefixChecks :=
  let b := (w.withPrefix S t D U C).quotedSelection S t D K
  let e := b.frame
  let r := b.selectedRank S t D
  le one e.trace.rows ⋏ le one e.trace.coordinates ⋏ lt e.i e.trace.degree ⋏
    gramFloor e.trace e.cut r e.u e.i U ⋏
    prefixPartners e.trace.generator e.trace.degree w.frame.cut e.u e.i C (partnerPrecision e)

theorem selected_partners :
    let b := w.quotedSelection S t D K
    let e := b.frame
    (Γ ⊢[PRAAx] lt e.i e.trace.degree) →
    (Γ ⊢[PRAAx] prefixPartners e.trace.generator e.trace.degree w.frame.cut e.u e.i C
      (partnerPrecision e)) →
    (Γ ⊢[PRAAx] gridPartners e.trace e.cut e.u e.i (w.prefixMap S t D C)
      (precisionFor e.trace e.cut e.margin.filling e.J e.V)) := by
  intro b e hi p
  let v := w.uniformQuote S t D K
  let a := v.orbit
  let r := a.selectedRank S t D
  let R := partnerPrecision e
  have hR : Γ ⊢[PRAAx] le one R :=
    paired_positive _ _ _ _ (le_trans (Common.one_le_succ _) (le_add_right _ _))
  have h := basis_partners a.profile a.frame.cut (v.gammaAmount S t D) (v.uniformVolumeAmount S t D)
    r (a.selectedBasis S t D) e.u e.i C R hi p hR
  change Γ ⊢[PRAAx] partnerDistances (TerminalLatticeSample.pool e.trace.generator e.trace.degree e.cut e.u)
    (w.prefixMap S t D C) e.trace.degree e.i R
  let T := TerminalLatticeSample.ratioList a.profile a.frame.cut (a.auxiliaryNumerator S t D)
    a.unitDenominator (a.uniformNumerator S t D v.projection.span.reader) a.unitDenominator
  have cut : e.cut = a.profile.basisCut T r (a.selectedBasis S t D) := by
    simp only [e,b,a,r,v,T,quotedSelection,uniformRatios,computedRatios,selected,prepared,orbit,
      withRatios,OrbitWitness.withRatios,OrbitWitness.profile,OrbitWitness.withBasis,
      OrbitWitness.selectedBasis,OrbitWitness.selectedRank,OrbitWitness.scheduledSteps,
      OrbitWitness.selectedParam,ratioData,Data.basisCut]
  rw [cut]
  exact h

theorem mirror_of_prefix (h : Γ ⊢[PRAAx] w.prefixChecks S t D K U C) :
    Γ ⊢[PRAAx] w.mirrorChecks S t D K U (w.prefixMap S t D C) := by
  let z := w.withPrefix S t D U C
  dsimp only [prefixChecks] at h
  ipra_rcases h as ⟨hb,hn,hi,floor,p⟩
  have test := z.selected_partners S t D K C hi p
  have eq : z.prefixMap S t D C = w.prefixMap S t D C := by
    simp only [z,prefixMap,mirrorSize,withPrefix,withMirror,mirrorSeed,withGramHeight,orbit,
      OrbitWitness.profile,OrbitWitness.selectedRank,OrbitWitness.scheduledSteps,OrbitWitness.selectedParam]
  rw [eq] at test
  exact .andI hb (.andI hn (.andI hi (.andI floor test)))

theorem frame_of_prefix
    (hq : Γ ⊢[PRAAx] le two w.projection.span.q) (hp : Γ ⊢[PRAAx] le two w.projection.span.p)
    (ranks : Γ ⊢[PRAAx] le one (w.orbit.selectedRank S t D) ⋏
      le (w.orbit.selectedRank S t D) w.orbit.frame.trace.columns)
    (field : Γ ⊢[PRAAx] fieldInput w.orbit.profile w.orbit.frame.cut (w.orbit.selectedRank S t D))
    (checks : Γ ⊢[PRAAx] w.prefixChecks S t D K U C) :
    let b := (w.withPrefix S t D U C).quotedSelection S t D K
    let e := b.frame
    let r := b.selectedRank S t D
    Γ ⊢[PRAAx] independentAt e.trace e.cut r e.u e.i ⋏
      comparisonAt e.trace e.cut r e.margin.filling e.J e.V e.u e.i :=
  w.frame_of_mirror S t D K U (w.prefixMap S t D C) hq hp ranks field
    (w.mirror_of_prefix S t D K U C checks)

#print axioms selected_partners
#print axioms mirror_of_prefix
#print axioms frame_of_prefix

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex.RegularWitness
