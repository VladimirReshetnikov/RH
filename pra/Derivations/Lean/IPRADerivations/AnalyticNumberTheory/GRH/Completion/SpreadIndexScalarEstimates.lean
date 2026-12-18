import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexRegularConstants
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleConstantQuotient

/-! # The scalar estimates for the scheduled determinant

At the actual selected rank and the computed sample mesh, both
sets of label bounds reduce exactly to comparisons on the rational
numbers chosen before adjoining the basis. The two matrix estimates
are unaffected by this reduction. -/

set_option autoImplicit false
set_option maxHeartbeats 670000
set_option maxRecDepth 16500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open NearRowsCofinal (cutoffCoordinate)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open RationalGaussianEmbedding (scalarOne)
open RationalMonicConstant (constant)
open RationalMonicQuotient (quotient)
open RationalScalarRows (rows)
open TerminalGeneratorMargin (strict)
open TerminalGramProducer (Rates)
open TerminalIndexStack.BasisExponents (gammaScale volumeScale)
open TerminalLatticeCyclic (normalized)
open TerminalRateAccount (rates)
open TerminalRateClearing (denominator)
open TerminalTraceGram (Data)

variable {Γ : List (Fm PTm 1)}

namespace TerminalLatticeSample

def matrixEstimates (a : Data 1) (L r : PTm 1) (z : Rates) (b : Margins) (u : PTm 1) :=
  let d := compile a L r u
  TerminalGeneratorFilling.filling a.filling a.rows a.coordinates b.filling ⋏
    strict b.selected z.selectedCap ⋏ strict b.short z.shortCap ⋏
    side r b d d.conjugate ⋏ side r b d d.original

def scalarPrices (g v : PTm 1) (z : Rates) (b : Margins) :=
  scalarPrice g b.gammaNum b.gammaDen z.gammaNum z.gammaDen ⋏
    scalarPrice v b.volumeNum b.volumeDen z.volumeNum z.volumeDen

theorem estimates_iff (a : Data 1) (L r : PTm 1) (z : Rates) (b : Margins) (u g v : PTm 1)
    (hm : Γ ⊢[PRAAx] le one a.degree)
    (labels : Γ ⊢[PRAAx] constantLabels (compile a L r u).gamma a.degree g ⋏
      constantLabels (compile a L r u).volume a.degree v) :
    Γ ⊢[PRAAx] Fm.iff (estimates a L r z b u)
      (matrixEstimates a L r z b u ⋏ scalarPrices g v z b) := by
  have G := scalar_iff b.gammaNum b.gammaDen z.gammaNum z.gammaDen hm labels.andE₁
  have V := scalar_iff b.volumeNum b.volumeDen z.volumeNum z.volumeDen hm labels.andE₂
  refine .andI ?_ ?_
  · ipra_enter [src] with [G,V]
    dsimp only [estimates] at src
    ipra_rcases src as ⟨fill,l,s,conj,orig,gamma,volume⟩
    exact .andI (.andI fill (.andI l (.andI s (.andI conj orig))))
      (.andI (G.iffMp gamma) (V.iffMp volume))
  · ipra_enter [src] with [G,V]
    have matrix := src.andE₁
    dsimp only [matrixEstimates] at matrix
    ipra_rcases matrix as ⟨fill,l,s,conj,orig⟩
    exact .andI fill (.andI l (.andI s (.andI conj (.andI orig
      (.andI (G.iffMpr src.andE₂.andE₁) (V.iffMpr src.andE₂.andE₂))))))

theorem basis_labels (a : Data 1) (L g v r C k u : PTm 1) :
    let m := a.degree
    let B := constant scalarOne m
    let T := ratioList a L (constant g m) B (constant v m) B
    let d := (ratioData a L).withBasis r (length T)
    let e := compile d (a.basisCut T r C) k u
    Γ ⊢[PRAAx] constantLabels e.gamma m g ⋏ constantLabels e.volume m v := by
  intro m B T d e
  let F := rows (normalized a.generator m) m
  let G := quotient F (constant g m) B m
  let V := quotient F (constant v m) B m
  have read := ratio_addresses (Γ := Γ) L G V (RationalConstantMatrix.segment C a.support r (pred m))
  exact .andI (constant_labels a.generator u read.andE₁) (constant_labels a.generator u read.andE₂)

#print axioms estimates_iff
#print axioms basis_labels

end TerminalLatticeSample

namespace SpreadRamifiedIndex.RegularWitness

open TerminalLatticeSample (ratioData ratioList compile constantLabels estimates matrixEstimates scalarPrices)
open private selectedParam from IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexWitness

variable (w : RegularWitness) (S : Inputs) (t D N : PTm 1)

def gammaAmount :=
  gammaScale w.orbit.profile w.orbit.frame.cut (w.orbit.selectedRank S t D)

def volumeAmount :=
  let o := w.orbit
  volumeScale o.profile o.frame.cut (o.selectedRank S t D) N
    (o.basisAllowance S t D) (o.readerPrice w.projection.span.reader) (o.blockPrice S t D)

theorem constant_pair_labels (g v : PTm 1) :
    let o := w.orbit
    let m := o.profile.degree
    let A := constant g m
    let V := constant v m
    let a := (w.computedRatios S t D A o.unitDenominator V o.unitDenominator).selected S t D
    let e := a.frame
    let d := compile e.trace e.cut (a.selectedRank S t D) e.u
    Γ ⊢[PRAAx] constantLabels d.gamma e.trace.degree g ⋏ constantLabels d.volume e.trace.degree v := by
  intro o m A V a e d
  let r := o.selectedRank S t D
  let T := ratioList o.profile o.frame.cut A o.unitDenominator V o.unitDenominator
  have tr : e.trace = (ratioData o.profile o.frame.cut).withBasis r (length T) := rfl
  have cut : e.cut = o.profile.basisCut T r (o.selectedBasis S t D) := by
    simp only [a,e,o,T,r,computedRatios,selected,prepared,orbit,withRatios,
      OrbitWitness.withRatios,OrbitWitness.profile,OrbitWitness.withBasis,OrbitWitness.selectedBasis,
      OrbitWitness.selectedRank,OrbitWitness.scheduledSteps,selectedParam,ratioData,Data.basisCut]
  unfold d
  rw [tr,cut]
  exact TerminalLatticeSample.basis_labels o.profile o.frame.cut g v r
    (o.selectedBasis S t D) (a.selectedRank S t D) e.u

theorem selected_labels :
    let a := (w.computedConstants S t D N).selected S t D
    let e := a.frame
    let d := compile e.trace e.cut (a.selectedRank S t D) e.u
    Γ ⊢[PRAAx] constantLabels d.gamma e.trace.degree (w.gammaAmount S t D) ⋏
      constantLabels d.volume e.trace.degree (w.volumeAmount S t D N) :=
  w.constant_pair_labels S t D (w.gammaAmount S t D) (w.volumeAmount S t D N)

theorem selected_estimates_iff (hm : Γ ⊢[PRAAx] le one w.orbit.profile.degree) :
    let a := (w.computedConstants S t D N).selected S t D
    let e := a.frame
    let k := a.selectedRank S t D
    let rate := rates e.arch (denominator S cutoffCoordinate t w.M) e.trace.columns
    Γ ⊢[PRAAx] Fm.iff (estimates e.trace e.cut k rate e.margin e.u)
      (matrixEstimates e.trace e.cut k rate e.margin e.u ⋏
        scalarPrices (w.gammaAmount S t D) (w.volumeAmount S t D N) rate e.margin) := by
  intro a e k rate
  exact TerminalLatticeSample.estimates_iff e.trace e.cut k rate e.margin e.u
    (w.gammaAmount S t D) (w.volumeAmount S t D N) hm (w.selected_labels S t D N)

#print axioms constant_pair_labels
#print axioms selected_labels
#print axioms selected_estimates_iff

end SpreadRamifiedIndex.RegularWitness

end LeanProofs.IPRA.AnalyticNumberTheory.GRH
