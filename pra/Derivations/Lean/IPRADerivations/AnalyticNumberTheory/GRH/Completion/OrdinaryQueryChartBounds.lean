import IPRADerivations.Analysis.LinearAlgebra.Gram.GaussianChartBounds
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQuerySampleTarget
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryTraceLists

/-! # Comparing the ordinary retained chart widths to the sample size

A pair of rank maps for each chart, one at each selected prime, suffices.
The remaining multiplicity is bounded by the source dimension. -/

set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 35000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.TraceScan

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Simultaneous (factorModulus)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryTraceOrder (levelMetric)
open PairedDiscriminants (RankLists RetainedTables)
open SpreadRamifiedIndex (RegularWitness)

variable (r : Request) (w : RegularWitness) (side : Bool) (s : PTm 1) (v : TraceScan) (D : RankLists 1)

def chartTests :=
  let a := sampleParametersAt r w one s one v.coordinates one
  let M := (querySpan r w.projection.span).N
  let ℓ := factorModulus side a.q a.p
  let S := (v.cuts r w side s).source
  le one v.coordinates ⋏ le v.coordinates (pw (a.k+cutoffCoordinate*a.b) (a.k*a.f)) ⋏
    le (v.classes*v.coordinates) s ⋏
    v.reference.moments v.length v.arg (succ a.ρ) (pw a.b (a.k*a.f)) a.cost v.classes ⋏
    RetainedTables.terms S a M v.real v.imag v.terms ⋏
    v.lists.tests v.source a ℓ M v.real v.imag v.terms (levelMetric cutoffCoordinate) ⋏
    v.lists.reductions v.source a ℓ M v.real v.imag v.terms (sampleTarget r w) D

theorem width_le (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) r.N)
    (h : [r.supplyGuard r.tailOrder] ⊢[PRAAx] v.chartTests r w side s D) :
    [r.supplyGuard r.tailOrder] ⊢[PRAAx] le (v.cuts r w side s).source.width (sampleCount r w) := by
  let a := sampleParametersAt r w one s one v.coordinates one
  let M := (querySpan r w.projection.span).N
  let ℓ := factorModulus side a.q a.p
  have entries := h.andE₂.andE₂.andE₂.andE₂.andE₂
  have cap := v.lists.width_le v.source a ℓ M v.real v.imag v.terms (G := levelMetric cutoffCoordinate) (D := sampleTarget r w) (A := D)
    (sampleTarget_valid r w hN) entries.andE₁ entries.andE₂
  exact cap

theorem of_charts (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) r.N)
    (h : [r.supplyGuard r.tailOrder] ⊢[PRAAx] v.chartTests r w side s D) :
    [r.supplyGuard r.tailOrder] ⊢[PRAAx] v.tests r w side s := by
  have width := v.width_le r w side s D hN h
  have dim := h.andE₂.andE₂.andE₁
  have bound := le_congr (mul_assoc _ _ _).eqSymm (.eqRefl _) (Common.mul_le_mul width dim)
  exact .andI (.andI h.andE₁ (.andI h.andE₂.andE₁ (.andI bound h.andE₂.andE₂.andE₂.andE₁)))
    (.andI h.andE₂.andE₂.andE₂.andE₂.andE₁ h.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁)

theorem prices_of_charts (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) r.N)
    (h : [r.supplyGuard r.tailOrder] ⊢[PRAAx] v.chartTests r w side s D) :
    [r.supplyGuard r.tailOrder] ⊢[PRAAx] cutPrices r w side s (v.cuts r w side s) :=
  v.prices r w side s hN (v.of_charts r w side s D hN h)

#print axioms width_le
#print axioms prices_of_charts

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.TraceScan
