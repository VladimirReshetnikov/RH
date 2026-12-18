import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexGramControl
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexMirrorGrid

/-! # Fix the mirrored addresses before pricing the frame

The auxiliary and volume corrections depend on both tables. Predict the
final address count from the two extra ratios and the support dimensions,
install the mirror first, then price the resulting ordinary witness.
The grid, correction amounts and Gram height can thus use the same list.
-/

set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex.RegularWitness

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length append_length stores stores_right)
open GaussianRationalMonicReduction (singleton_length)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open RationalConstantMatrix (segment segment_length)
open TerminalLatticeSample (mirrorTrace ratioList)
open TerminalTraceGram (Data)
open private OrbitWitness.selectedParam from
  IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexWitness

variable {Γ : List (Fm PTm 1)} (w : RegularWitness) (S : Inputs) (t D K U C : PTm 1)

def mirrorSize :=
  let a := w.orbit
  length a.frame.cut + one + one + a.profile.support * a.selectedRank S t D

def mirrorSeed : RegularWitness :=
  let a := w.orbit
  let b := a.profile
  let p := mirrorTrace b (a.selectedRank S t D) C (w.mirrorSize S t D)
  let K := TerminalReferenceGram.budget b.filling b.rows b.coordinates
  { w with frame := { w.frame with
      trace := { w.frame.trace with conjugate := p.conjugate }
      J := b.coordinates*(K*one) } }

def withMirror := (w.mirrorSeed S t D C).withGramHeight S t D U

def beforeBasis := ((w.uniformQuote S t D K).uniformRatios S t D).orbit

private theorem list_size (a : Data 1) (L r A B X Y Z : PTm 1) :
    Γ ⊢[PRAAx] length (a.basisCut (ratioList a L A B X Y) r Z) ≐
      length L + one + one + a.support*r :=
  (append_length _ _).eqTrans (congrAdd
    ((append_length _ _).eqTrans (congrAdd
      ((append_length _ _).eqTrans (congrAdd (.eqRefl _) (singleton_length _))) (singleton_length _)))
    (segment_length _ _ _ _))

theorem mirror_size :
    let e := (w.quotedSelection S t D K).frame
    Γ ⊢[PRAAx] length e.cut ≐ w.mirrorSize S t D := by
  intro e
  let b := w.uniformQuote S t D K
  let a := b.orbit
  let r := a.selectedRank S t D
  have h := list_size (Γ := Γ) a.profile a.frame.cut r (a.auxiliaryNumerator S t D)
    a.unitDenominator (a.uniformNumerator S t D b.projection.span.reader) a.unitDenominator
    ((b.uniformRatios S t D).orbit.selectedBasis S t D)
  simpa only [e,a,b,r,mirrorSize,quotedSelection,selected,prepared,uniformQuote,uniformRatios,computedRatios,
    withRatios,orbit,OrbitWitness.withBasis,OrbitWitness.withRatios,OrbitWitness.profile,
    OrbitWitness.selectedBasis,OrbitWitness.selectedRank,OrbitWitness.scheduledSteps,
    OrbitWitness.selectedParam,Data.basisCut,TerminalLatticeSample.ratioData] using h

theorem mirror_layout :
    let z := w.withMirror S t D U C
    let a := z.beforeBasis S t D K
    let b := z.quotedSelection S t D K
    let e := b.frame
    let r := b.selectedRank S t D
    e.trace = (mirrorTrace a.profile r C (z.mirrorSize S t D)).withBasis r (length a.frame.cut) ∧
      e.J = a.profile.coordinates * (e.margin.filling * one) := by
  intro z a b e r
  simp only [e,a,b,r,z,beforeBasis,withMirror,mirrorSeed,mirrorSize,mirrorTrace,quotedSelection,
    withGramHeight,uniformQuote,uniformRatios,selected,prepared,computedRatios,withRatios,orbit,
    OrbitWitness.withBasis,OrbitWitness.profile,OrbitWitness.withRatios,OrbitWitness.selectedRank,
    OrbitWitness.scheduledSteps,OrbitWitness.selectedParam,Data.withBasis,
    TerminalLatticeSample.ratioData,TerminalLatticeSample.signedRadii]
  exact ⟨trivial,trivial⟩

theorem mirror_stored :
    let a := w.beforeBasis S t D K
    let b := w.quotedSelection S t D K
    Γ ⊢[PRAAx] stores b.frame.cut (length a.frame.cut)
      (segment (a.selectedBasis S t D) a.profile.support (b.selectedRank S t D) (pred a.profile.degree)) := by
  intro a b
  simp only [a,b,beforeBasis,quotedSelection,selected,prepared,OrbitWitness.withBasis,
    OrbitWitness.profile,OrbitWitness.selectedRank,OrbitWitness.selectedBasis,
    OrbitWitness.scheduledSteps,OrbitWitness.selectedParam,Data.basisCut,Data.withBasis]
  exact stores_right _ _

#print axioms mirror_size
#print axioms mirror_layout
#print axioms mirror_stored

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex.RegularWitness
