import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryChartBounds
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.SpreadSplitBesselScans

/-! # The ordinary cut prices from static split bases

This form of the test requires no rank programs or bounds on
stabilizer sizes. The columns of the chart, scalar summands and
a basis of their projection and dual rows determine the programs. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 35000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.TraceScan

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Simultaneous (factorModulus)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryTraceOrder (levelMetric)
open PairedDiscriminants (RankLists RetainedTables)
open PrimeRemainderAdmissibleRanks (nearRank)
open SpreadBesselScale (sourceRank)
open SpreadLinkChosenPrime (rank)
open SpreadRamifiedIndex (RegularWitness)
open SpreadSplit.Bessel.Rows (ScanBases)

variable (r : Request) (w : RegularWitness) (side : Bool) (s : PTm 1) (v : TraceScan) (D : ScanBases 1)

def splitMaps : RankLists 1 :=
  let a := sampleParametersAt r w one s one v.coordinates one
  let e := querySpan r w.projection.span
  D.maps v.lists v.source a (factorModulus side a.q a.p) e.N v.real v.imag v.terms
    e.q e.p (rank (nearRank cutoffCoordinate)) (sourceRank cutoffCoordinate) e.f

def splitTests :=
  let a := sampleParametersAt r w one s one v.coordinates one
  let e := querySpan r w.projection.span
  let ℓ := factorModulus side a.q a.p
  let S := (v.cuts r w side s).source
  le one v.coordinates ⋏ le v.coordinates (pw (a.k+cutoffCoordinate*a.b) (a.k*a.f)) ⋏
    le (v.classes*v.coordinates) s ⋏
    v.reference.moments v.length v.arg (succ a.ρ) (pw a.b (a.k*a.f)) a.cost v.classes ⋏
    RetainedTables.terms S a e.N v.real v.imag v.terms ⋏
    v.lists.tests v.source a ℓ e.N v.real v.imag v.terms (levelMetric cutoffCoordinate) ⋏
    D.tests v.lists v.source a ℓ e.N v.real v.imag v.terms
      e.q e.p (rank (nearRank cutoffCoordinate)) (sourceRank cutoffCoordinate) e.f

theorem charts_of_split (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) r.N)
    (h : [r.supplyGuard r.tailOrder] ⊢[PRAAx] v.splitTests r w side s D) :
    [r.supplyGuard r.tailOrder] ⊢[PRAAx] v.chartTests r w side s (v.splitMaps r w side s D) := by
  let a := sampleParametersAt r w one s one v.coordinates one
  let e := querySpan r w.projection.span
  let ℓ := factorModulus side a.q a.p
  have bounds := bessel_fields r w side hN
  have prices := h.andE₂.andE₂.andE₂
  have lists := prices.andE₂.andE₂
  have maps := D.reductions v.lists v.source a ℓ e.N v.real v.imag v.terms
    e.q e.p (rank (nearRank cutoffCoordinate)) (sourceRank cutoffCoordinate) e.f
    (G := levelMetric cutoffCoordinate) bounds.andE₁.andE₁ bounds.andE₂.andE₁.andE₁ lists.andE₁ lists.andE₂
  exact .andI h.andE₁ (.andI h.andE₂.andE₁ (.andI h.andE₂.andE₂.andE₁
    (.andI prices.andE₁ (.andI prices.andE₂.andE₁ (.andI lists.andE₁ maps)))))

theorem width_of_split (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) r.N)
    (h : [r.supplyGuard r.tailOrder] ⊢[PRAAx] v.splitTests r w side s D) :
    [r.supplyGuard r.tailOrder] ⊢[PRAAx] le (v.cuts r w side s).source.width (sampleCount r w) :=
  v.width_le r w side s (v.splitMaps r w side s D) hN (v.charts_of_split r w side s D hN h)

theorem prices_of_split (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) r.N)
    (h : [r.supplyGuard r.tailOrder] ⊢[PRAAx] v.splitTests r w side s D) :
    [r.supplyGuard r.tailOrder] ⊢[PRAAx] cutPrices r w side s (v.cuts r w side s) :=
  v.prices_of_charts r w side s (v.splitMaps r w side s D) hN (v.charts_of_split r w side s D hN h)

#print axioms width_of_split
#print axioms prices_of_split

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.TraceScan
