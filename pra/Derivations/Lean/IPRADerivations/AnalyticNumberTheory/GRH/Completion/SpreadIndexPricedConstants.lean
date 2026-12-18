import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexScalarQuote

/-! # Both scalar estimates at the computed sample precision

Choose the logarithmic allowances from the initial coefficient list.
Set the two intermediate radii to the actual absolute values before
computing the observation mesh. The remaining rate geometry uses
these particular signed allowances. -/

set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 16500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex.RegularWitness

open_ipra
open LeanProofs.IPRA.Analysis
open NearRowsCofinal (cutoffCoordinate)
open PrimeRemainderCenterName (source)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open PrimeWindowSupplyCofinal (cutoffWithSupply)
open PrimeWindowTowerFinalSubstitution (supplyThreshold)
open TerminalRateSelected (limit)
open RationalPrimeValuation (denominator_positive)
open TerminalIndexStack.BasisExponents (gamma_nonzero)
open TerminalLatticeSample (estimates fieldInput matrixEstimates independentAt comparisonAt)
open TerminalRateAccount (rates scalarQuote quote_fits)
open TerminalRateClearing (denominator)

variable {Γ : List (Fm PTm 1)} (w : RegularWitness) (S : Inputs) (t D N K : PTm 1)

def quoted : RegularWitness :=
  let a := scalarQuote w.frame.arch (w.gammaAmount S t D) (w.volumeDivisor S t D N)
    (denominator S cutoffCoordinate t w.M) K
  { w with frame := { w.frame with arch := a } }

def priced := (w.quoted S t D N K).exactMargins S t D N

theorem quoted_limits (hd : Γ ⊢[PRAAx] le one (denominator S cutoffCoordinate t w.M)) :
    Γ ⊢[PRAAx] (w.quoted S t D N K).scalarLimits S t D N :=
  quote_fits w.frame.arch K w.projection.columns
    (gamma_nonzero w.orbit.profile w.orbit.frame.cut (w.orbit.selectedRank S t D))
    (denominator_positive (w.reserve S t D) (var 0) N) hd

theorem priced_estimates (hm : Γ ⊢[PRAAx] le one w.orbit.profile.degree)
    (hd : Γ ⊢[PRAAx] le one (denominator S cutoffCoordinate t w.M)) :
    let v := w.priced S t D N K
    let a := (v.computedConstants S t D N).selected S t D
    let e := a.frame
    let k := a.selectedRank S t D
    let rate := rates e.arch (denominator S cutoffCoordinate t w.M) e.trace.columns
    (Γ ⊢[PRAAx] matrixEstimates e.trace e.cut k rate e.margin e.u) →
      (Γ ⊢[PRAAx] estimates e.trace e.cut k rate e.margin e.u) :=
  (w.quoted S t D N K).exact_estimates S t D N hm (w.quoted_limits S t D N K hd)

def pricedTests :=
  let v := w.priced S t D N K
  let o := v.orbit
  let a := (v.computedConstants S t D N).selected S t D
  let e := a.frame
  let k := a.selectedRank S t D
  let rate := rates e.arch (denominator S cutoffCoordinate t w.M) e.trace.columns
  fieldInput o.profile o.frame.cut (o.selectedRank S t D) ⋏
    o.addressTests S t D ⋏ o.primaryAt S t D w.projection.span.reader N ⋏
    matrixEstimates e.trace e.cut k rate e.margin e.u ⋏ lt e.i e.trace.degree ⋏
    independentAt e.trace e.cut k e.u e.i ⋏
    comparisonAt e.trace e.cut k e.margin.filling e.J e.V e.u e.i ⋏ a.rateGeometry S t D

theorem primary_of_priced (hd : Γ ⊢[PRAAx] le one (denominator S cutoffCoordinate t w.M))
    (h : Γ ⊢[PRAAx] w.pricedTests S t D N K) :
    Γ ⊢[PRAAx] (w.priced S t D N K).primaryTests S t D N := by
  dsimp only [pricedTests] at h
  ipra_rcases h as ⟨field,addresses,localTests,matrix,rest⟩
  have est := w.priced_estimates S t D N K field.andE₁ hd matrix
  exact .andI field (.andI addresses (.andI localTests (.andI est rest)))

theorem determinant_of_priced
    (left : S.leftModulus = num 18480)
    (sources : Γ ⊢[PRAAx] source S.leftModulus S.twist ⋏ source S.rightModulus S.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithSupply supplyThreshold S t) cutoffCoordinate)
    (div : Γ ⊢[PRAAx] dvd S.leftModulus (two*(S.twist+one)))
    (bounds : Γ ⊢[PRAAx] le one D ⋏ le D (limit S cutoffCoordinate))
    (orbit : Γ ⊢[PRAAx] w.orbit.orbitData S t D)
    (h : Γ ⊢[PRAAx] w.pricedTests S t D N K) :
    Γ ⊢[PRAAx] ((w.priced S t D N K).computedConstants S t D N).determinantTests S t D := by
  have hd := (TerminalRateClearing.exact_scale S cutoffCoordinate t w.M sources.andE₁ sources.andE₂
    (le_trans (le_add_right _ _) (le_trans (le_add_right _ _) large)) orbit.andE₁.andE₁).andE₁
  exact (w.priced S t D N K).determinant_of_primary S t D N left sources large div bounds orbit
    (w.primary_of_priced S t D N K hd h)

#print axioms primary_of_priced
#print axioms determinant_of_priced
#print axioms quoted_limits
#print axioms priced_estimates

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex.RegularWitness
