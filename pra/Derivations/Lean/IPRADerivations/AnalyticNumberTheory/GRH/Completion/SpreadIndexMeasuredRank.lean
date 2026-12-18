import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexMeasuredUnits
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexPaddedRadii

/-! # Rank and radii of measured unit packets

The actual coefficient list stores W and uses unit columns to complete
the table. This identifies the selected radius with the Gram determinant
of W and the auxiliary radius with one. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 42000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex.OrbitWitness

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (identity)
open LeanProofs.IPRA.Foundations.SequenceComposition (length stores stores_right)
open GaussianRationalRowIndependence (transpose)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open RationalAddressMap (decoderList indexPool)
open RationalConstantMatrix (segment)
open RationalFullRankSolver (fullColumns)
open RationalGaussianProduct (embeds)
open RationalMatrixAlgebra (matMul)
open RationalPaddedBasis (completed)
open RationalPositiveCover (top bottom)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open TerminalLatticeSample (referenceAt independentAt unitList unitEntries unit_entries unit_decoder
  unit_append unitTable unit_embeds unit_rank unit_lookup)
open TerminalRateAccount (Radii)
open private RegularWitness.for_completed from
  IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexPaddedRadii
open private RegularWitness.list_size from
  IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexMirrorFrame

variable {Γ : List (Fm PTm 1)} (w : OrbitWitness) (S : Inputs) (t D : PTm 1)

def directBasis := (w.measuredUnits S t D).measuredBasis S t D

theorem direct_size :
    Γ ⊢[PRAAx] length (w.directBasis S t D).frame.cut ≐ w.measuredSize S t D := by
  let a := w.measuredUnits S t D
  exact RegularWitness.list_size a.measuredProfile a.frame.cut (w.selectedRank S t D)
    _ _ _ _ (w.selectedW S t D)

theorem direct_stored :
    let a := w.measuredUnits S t D
    let o := length (a.measuredList S t D)
    let L := (w.directBasis S t D).frame.cut
    let W := w.selectedW S t D
    Γ ⊢[PRAAx] stores L o (segment W w.maps.rows (w.selectedRank S t D) (pred one)) := by
  intro a o L W
  exact stores_right (a.measuredList S t D) (segment W w.maps.rows (w.selectedRank S t D) (pred one))

theorem direct_units :
    let L := (w.directBasis S t D).frame.cut
    Γ ⊢[PRAAx] unitEntries L ⋏ le two (length (decoderList unitList)) := by
  intro L
  have h := unit_decoder (Γ := Γ) (unit_entries (n := 1))
  refine .andI ?_ h.andE₂
  simp only [L,directBasis,measuredBasis,TerminalTraceGram.Data.basisCut,measuredList,
    TerminalLatticeSample.ratioList]
  exact unit_append _ (unit_append _ (unit_append _ h.andE₁))

theorem direct_layout (u : PTm 1) :
    let a := w.measuredUnits S t D
    let e := (w.directBasis S t D).frame
    let r := w.selectedRank S t D
    let X := w.maps.rows
    let v := w.frame.trace.columns
    let k := length (decoderList unitList)
    let o := length (a.measuredList S t D)
    referenceAt e.trace e.cut r u zero =
      unitTable (TerminalLatticeSample.pool e.trace.generator one e.cut u) (indexPool k) (identity k) X v r o := rfl

theorem direct_entries (u : PTm 1)
    (hr : Γ ⊢[PRAAx] le one (w.selectedRank S t D) ⋏
      le (w.selectedRank S t D) w.frame.trace.columns) :
    let e := (w.directBasis S t D).frame
    let X := w.maps.rows
    let r := w.selectedRank S t D
    let v := w.frame.trace.columns
    Γ ⊢[PRAAx] embeds (completed (w.selectedW S t D) X r v)
      (referenceAt e.trace e.cut r u zero) (X+v) v := by
  intro e X r v
  have h := w.direct_units (Γ := Γ) S t D
  rw [w.direct_layout S t D u]
  exact unit_embeds (unit_lookup e.trace.generator u h.andE₂ h.andE₁)
    (w.direct_stored S t D) hr.andE₁ hr.andE₂

theorem direct_rank (u : PTm 1)
    (hr : Γ ⊢[PRAAx] le one (w.selectedRank S t D) ⋏
      le (w.selectedRank S t D) w.frame.trace.columns)
    (full : Γ ⊢[PRAAx] fullColumns (w.selectedW S t D) w.maps.rows (w.selectedRank S t D)) :
    let e := (w.directBasis S t D).frame
    Γ ⊢[PRAAx] independentAt e.trace e.cut (w.selectedRank S t D) u zero := by
  intro e
  have h := w.direct_units (Γ := Γ) S t D
  unfold independentAt
  rw [w.direct_layout S t D u]
  exact unit_rank (unit_lookup e.trace.generator u h.andE₂ h.andE₁)
    (w.direct_stored S t D) hr.andE₁ hr.andE₂ full

def directRadii :=
  let e := (w.directBasis S t D).frame
  let r := w.selectedRank S t D
  Radii.forMatrix one (referenceAt e.trace e.cut r zero zero)
    (e.trace.rows*e.trace.classes) e.trace.columns r zero

def measuredGram :=
  let W := w.selectedW S t D
  let X := w.maps.rows
  let r := w.selectedRank S t D
  determinant (matMul (transpose W X r) W r X r) r

theorem direct_radii
    (hr : Γ ⊢[PRAAx] le one (w.selectedRank S t D) ⋏
      le (w.selectedRank S t D) w.frame.trace.columns) :
    let b := w.directRadii S t D
    let q := w.measuredGram S t D
    Γ ⊢[PRAAx] b.selectedNum ≐ top q ⋏ b.selectedDen ≐ bottom q ⋏
      b.shortNum ≐ one ⋏ b.shortDen ≐ one :=
  RegularWitness.for_completed hr.andE₂ (w.direct_entries S t D zero hr)

#print axioms direct_size
#print axioms direct_rank
#print axioms direct_radii

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex.OrbitWitness
