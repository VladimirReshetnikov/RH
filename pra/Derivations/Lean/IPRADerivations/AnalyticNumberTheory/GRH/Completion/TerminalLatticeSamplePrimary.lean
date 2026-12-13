import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleSides
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleRequest

/-! Reduce both self estimates in the sample certificate to primary determinants and one price comparison. -/

set_option autoImplicit false
set_option maxHeartbeats 870000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample

open_ipra
open LeanProofs.IPRA.Analysis
open TerminalTraceGram (Data)
open TerminalGramProducer (Rates)
open TerminalGeneratorMargin (strict)
open RationalArgmin (rationalLE)
open GaussianRationalRankNullityCriterion (rank)
open GaussianRationalRowIndependence (transpose)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open SourceCoefficientReductionCellDiagram (cellDiagram)
open SourceCoefficientReductionPivotMember (heightTotal)
open SpreadColumnBasis (classColumns lifted)
open TerminalSourceFamilyTable (familyAt tableSize columns)

variable {Γ : List (Fm PTm 1)}

def primarySide (r : PTm 1) (b : Margins) (d : Data 1) (P : PTm 1) :=
  primaryCaps d.filling P d.degree d.classes d.rows d.coordinates d.columns d.group d.support r b.selected

def primaryChecks (a : Data 1) (L r : PTm 1) (z : Rates) (b : Margins) (S q l u : PTm 1) :=
  let d := compile a L r u
  strict b.selected z.selectedCap ⋏ strict b.short z.shortCap ⋏ rationalLE (shortPrice S q l) b.short ⋏
  primarySide r b d d.conjugate ⋏ primarySide r b d d.original ⋏
  scalar d.gamma a.degree b.gammaNum b.gammaDen z.gammaNum z.gammaDen ⋏
  scalar d.volume a.degree b.volumeNum b.volumeDen z.volumeNum z.volumeDen

theorem caps_of_primary (a : Data 1) (L₀ r : PTm 1) (z : Rates) (b : Margins)
    (S q l u A B m P P' : PTm 1)
    (hl : Γ ⊢[PRAAx] lt l (tableSize S)) (ht : Γ ⊢[PRAAx] le one (length (familyAt S q l)))
    (hg : Γ ⊢[PRAAx] le one a.group)
    (e : Γ ⊢[PRAAx] r ≐ rank A a.columns m) :
    let D := cellDiagram S q l
    let x := columns S
    let k := TerminalReferenceGram.count D x
    let w := SpreadColumnBasis.width D x*a.classes
    let L := library L₀ a.degree (succ (pw q (heightTotal S l)))
    let Z := book L₀ (classColumns D x a.classes) k a.group a.classes w
    let J := fun C => lifted A B C Z a.classes a.columns m w
    let data := markedData (packetData a (J P) (J P')) D x
    let margins := markedMargins b D x
    (Γ ⊢[PRAAx] rank (transpose B a.columns w) w a.columns ≐ a.columns) →
    (Γ ⊢[PRAAx] primaryChecks data L r z margins S q l u) →
    (Γ ⊢[PRAAx] sampleCaps data L r z margins u) := by
  intro D x k w L Z J data margins full h
  have h₁ := h.andE₂.andE₂
  have get := fun C => side_of_primary S q l a.generator L₀ u a.degree a.classes a.group a.support
    A B C a.columns m r b.short b.selected hl ht hg e h₁.andE₁ full
  exact .andI h.andE₁ (.andI h.andE₂.andE₁ (.andI (get P' h₁.andE₂.andE₁)
    (.andI (get P h₁.andE₂.andE₂.andE₁) h₁.andE₂.andE₂.andE₂)))

#print axioms caps_of_primary

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample
