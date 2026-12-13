import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleMarked
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalReferenceGramCell

/-! Obtain the rank and root bound for the determinant formed
with the actual filling of an occupied source cell. The sample
minor and comparison are on the unfilled class coordinates. -/

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 7100

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample

open_ipra
open LeanProofs.IPRA.Analysis
open TerminalTraceGram (Data)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open SourceCoefficientReductionCellDiagram (cellDiagram)
open TerminalGramProducer (Rates)
open TerminalJoinCeiling (scalarFullRank archimedeanRootCap)
open TerminalReferenceGram (full_of_cell)
open TerminalSourceFamilyTable (familyAt tableSize columns)

variable {Γ : List (Fm PTm 1)}

theorem rank_and_cap_of_cell (a : Data 1) (L r : PTm 1) (z : Rates) (b : Margins)
    (S q c E V u i j l W Dc pCap : PTm 1) (alpha epsilon : ZT 1)
    (hc : Γ ⊢[PRAAx] lt c (tableSize S))
    (ht : Γ ⊢[PRAAx] le one (length (familyAt S q c)))
    (hr : Γ ⊢[PRAAx] le one r) (hk : Γ ⊢[PRAAx] le r a.columns)
    (hx : Γ ⊢[PRAAx] le one a.support) (hz : Γ ⊢[PRAAx] z.positive)
    (hd : Γ ⊢[PRAAx] le one Dc) :
    let D := cellDiagram S q c
    let A := markedData a D (columns S)
    let B := markedMargins b D (columns S)
    let J := filledLoss A B E
    let x := fixed A L r
    (Γ ⊢[PRAAx] fieldInput A L r) → (Γ ⊢[PRAAx] liveEntries A L r j l) →
    (Γ ⊢[PRAAx] sampleCaps A L r z B u) →
    (Γ ⊢[PRAAx] le (combinedGrid A L r z B J V) u) →
    (Γ ⊢[PRAAx] lt i a.degree) →
    (Γ ⊢[PRAAx] coordinateMinor A L r u i W) →
    (Γ ⊢[PRAAx] le (heightAt A L r (referenceAt A L r u i)) V) →
    (Γ ⊢[PRAAx] rawComparison A L r B E V u i) →
    (Γ ⊢[PRAAx] withinCeiling x r z Dc a.columns pCap alpha epsilon) →
    (Γ ⊢[PRAAx] scalarFullRank x.F (x.H r) a.degree ⋏
      archimedeanRootCap x.F (x.H r) a.degree one Dc a.columns r pCap alpha epsilon) := by
  intro D A B J x f t caps hu hi minor hV p pay
  have filled := full_of_cell S q c hc ht
  have h := frame_of_marking a L r z b D (columns S) E V u i W filled hr hk hx hz
    caps hu hi minor hV p
  ipra_rcases h as ⟨dims,gridBound,upper,frame⟩
  exact rank_and_cap A L r z B J V u i j l Dc pCap alpha epsilon hd
    f t dims gridBound upper frame pay

#print axioms rank_and_cap_of_cell

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample
