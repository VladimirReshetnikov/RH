import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexAdjustedFrame

/-! # The estimates after changing the common filling

Only one nonzero entry of the original filling is required for the
local adjustment. All determinant and comparison tests use the
adjusted filling and its recomputed cap. In particular, the full
cost of the change must fit the selected and auxiliary estimates. -/

set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex.RegularWitness

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell)
open NearRowsCofinal (cutoffCoordinate)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open RationalPrimeValuation (nonzero)
open TerminalGainArchCofinal (level)
open TerminalGainCofinalSource (data)
open TerminalGeneratorMargin (strict)
open TerminalLatticeSample (fieldInput compile side independentAt comparisonAt)
open TerminalRateAccount (rates)
open TerminalRateClearing (denominator)
open TerminalStandardTail (valid)

variable {Γ : List (Fm PTm 1)} (w : RegularWitness) (S : Inputs) (t D N K : PTm 1)

def liveFilling (i k : PTm 1) :=
  let a := w.frame.trace
  lt i a.rows ⋏ lt k a.coordinates ⋏ nonzero (cell a.filling i k)

def adjustedTests :=
  let v := (w.adjustedFrame S t D).priced S t D N K
  let o := v.orbit
  let a := (v.computedConstants S t D N).selected S t D
  let e := a.frame
  let k := a.selectedRank S t D
  let rate := rates e.arch (denominator S cutoffCoordinate t w.M) e.trace.columns
  let b := e.margin
  let c := compile e.trace e.cut k e.u
  fieldInput o.profile o.frame.cut (o.selectedRank S t D) ⋏ o.addressTests S t D ⋏
    (strict b.selected rate.selectedCap ⋏ strict b.short rate.shortCap ⋏
      side k b c c.conjugate ⋏ side k b c c.original) ⋏
    lt e.i e.trace.degree ⋏ independentAt e.trace e.cut k e.u e.i ⋏
    comparisonAt e.trace e.cut k b.filling e.J e.V e.u e.i ⋏ a.rateGeometry S t D

theorem priced_of_adjusted {i k : PTm 1}
    (ok : Γ ⊢[PRAAx] valid (data S cutoffCoordinate t w.M (level S cutoffCoordinate t D)) (var 0))
    (live : Γ ⊢[PRAAx] w.liveFilling i k)
    (h : Γ ⊢[PRAAx] w.adjustedTests S t D N K) :
    Γ ⊢[PRAAx] (w.adjustedFrame S t D).pricedTests S t D N K := by
  have localTests := w.adjusted_at S t D ok live.andE₁ live.andE₂.andE₁ live.andE₂.andE₂ N K
  have cap := w.adjusted_filling (Γ := Γ) S t D N K
  dsimp only [adjustedTests] at h
  ipra_rcases h as ⟨field,addresses,caps,rest⟩
  exact .andI field (.andI addresses (.andI localTests (.andI (.andI cap caps) rest)))

#print axioms priced_of_adjusted

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex.RegularWitness
