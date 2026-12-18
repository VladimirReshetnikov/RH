import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexGramControl

/-! # The three remaining estimates for a quoted projection

Separate the strict margins, the two sampled table bounds and the
geometric inequality from the choice of field, frame and addresses. -/

set_option autoImplicit false
set_option maxHeartbeats 970000
set_option maxRecDepth 23000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex.RegularWitness

open_ipra
open NearRowsCofinal (cutoffCoordinate)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open TerminalGeneratorMargin (strict)
open TerminalLatticeSample (comparisonAt compile fieldInput independentAt side)
open TerminalRateAccount (rates)
open TerminalRateClearing (denominator)

variable {Γ : List (Fm PTm 1)} (w : RegularWitness) (S : Inputs) (t D K : PTm 1)

def quoteStrict :=
  let e := (w.quotedSelection S t D K).frame
  let rate := rates e.arch (denominator S cutoffCoordinate t w.M) e.trace.columns
  strict e.margin.selected rate.selectedCap ⋏ strict e.margin.short rate.shortCap

def quoteSides :=
  let a := w.quotedSelection S t D K
  let e := a.frame
  let k := a.selectedRank S t D
  let c := compile e.trace e.cut k e.u
  side k e.margin c c.conjugate ⋏ side k e.margin c c.original

def quoteRemainder :=
  w.quoteStrict S t D K ⋏ w.quoteSides S t D K ⋏ archGeometry S t D (w.quotedSelection S t D K)

theorem caps_of_quote
    (input : let o := (w.uniformQuote S t D K).orbit
      Γ ⊢[PRAAx] fieldInput o.profile o.frame.cut (o.selectedRank S t D) ⋏ o.addressTests S t D)
    (frame : let a := w.quotedSelection S t D K
      let e := a.frame
      let r := a.selectedRank S t D
      Γ ⊢[PRAAx] lt e.i e.trace.degree ⋏ independentAt e.trace e.cut r e.u e.i ⋏
        comparisonAt e.trace e.cut r e.margin.filling e.J e.V e.u e.i)
    (rest : Γ ⊢[PRAAx] w.quoteRemainder S t D K) :
    Γ ⊢[PRAAx] w.uniformCaps S t D K := by
  unfold quoteRemainder at rest
  ipra_rcases rest as ⟨margins,bounds,geometry⟩
  exact .andI input.andE₁ (.andI input.andE₂
    (.andI (.andI margins.andE₁ (.andI margins.andE₂ bounds))
      (.andI frame.andE₁ (.andI frame.andE₂.andE₁ (.andI frame.andE₂.andE₂ geometry)))))

#print axioms caps_of_quote

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex.RegularWitness
