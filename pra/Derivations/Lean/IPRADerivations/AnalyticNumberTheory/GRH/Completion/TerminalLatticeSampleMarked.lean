import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleFilling
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalReferenceGramMarking

/-! Take the filling, both dimensions and the coefficient bound from
the marking program. Use them in the frame test and in the sample
estimates on the same mesh. -/

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 7100

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample

open_ipra
open LeanProofs.IPRA.Analysis
open TerminalTraceGram (Data)
open TerminalFillingProductAction (retainedFillingCount)
open TerminalGramProducer (Rates)
open TerminalReferenceGram (budget count full)

variable {Γ : List (Fm PTm 1)}

def markedData (a : Data 1) (D d : PTm 1) : Data 1 :=
  { a with filling := TerminalReferenceGram.selected D d, coordinates := count D d, rows := retainedFillingCount D d }

def markedMargins (b : Margins) (D d : PTm 1) : Margins :=
  { b with filling := budget (TerminalReferenceGram.selected D d) (retainedFillingCount D d) (count D d) }

theorem frame_of_marking (a : Data 1) (L r : PTm 1) (z : Rates) (b : Margins)
    (D d E V u i W : PTm 1)
    (hf : Γ ⊢[PRAAx] full D d)
    (hr : Γ ⊢[PRAAx] le one r) (hk : Γ ⊢[PRAAx] le r a.columns)
    (hx : Γ ⊢[PRAAx] le one a.support) (hz : Γ ⊢[PRAAx] z.positive) :
    let A := markedData a D d
    let B := markedMargins b D d
    let J := filledLoss A B E
    (Γ ⊢[PRAAx] sampleCaps A L r z B u) →
    (Γ ⊢[PRAAx] le (combinedGrid A L r z B J V) u) →
    (Γ ⊢[PRAAx] lt i a.degree) →
    (Γ ⊢[PRAAx] coordinateMinor A L r u i W) →
    (Γ ⊢[PRAAx] le (heightAt A L r (referenceAt A L r u i)) V) →
    (Γ ⊢[PRAAx] rawComparison A L r B E V u i) →
    (Γ ⊢[PRAAx] dimensions A r z ⋏ le (grid A L r z B) u ⋏
      estimates A L r z B u ⋏ frameChecks A L r B J V u i) := by
  intro A B J caps hu hi minor hV p
  have h := frame_of_filling A L r z B E V u i W hr hk hx hz hf caps
    (le_trans (le_add_left (advanceGrid A L B.filling J V) (grid A L r z B)) hu) hi minor hV p
  exact .andI h.andE₁ (.andI (le_trans (le_add_right (grid A L r z B) (advanceGrid A L B.filling J V)) hu) h.andE₂)

#print axioms frame_of_marking

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample
