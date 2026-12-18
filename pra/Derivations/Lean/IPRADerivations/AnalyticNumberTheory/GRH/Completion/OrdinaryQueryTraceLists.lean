import IPRADerivations.Analysis.LinearAlgebra.Gram.GaussianTraceLists
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryCutPairs
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryFrameBase
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryTraceMetric

/-! # Trace and lattice data for the ordinary cut prices

The trace metric is computed by the ordinary order. The common
mark bound is the actual width of the four retained lists, and the
number of samples is the cardinality of the filtered subgroup.
No auxiliary orbit dimensions enter the local calculations. -/

set_option autoImplicit false
set_option maxHeartbeats 2750000
set_option maxRecDepth 35000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Simultaneous (factorModulus)
open LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers (Reference)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (fact_pos)
open GaussianMatrixEnergy (KeyedTerms)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryTraceOrder (levelMetric level_metric)
open PairedDiscriminants (Cut TraceLists RetainedTables ScanReference)
open RationalMatrixAlgebra (identityMat)
open SpreadLinkRatio (scale)
open SpreadRamifiedIndex (RegularWitness)
open FinalLevelPlaceCount (fullCount)

structure TraceScan where
  coordinates : PTm 1
  terms : KeyedTerms 1
  real : Cut 2
  imag : Cut 2
  reference : Reference
  length : PTm 1
  arg : PTm 1
  classes : PTm 1
  lists : TraceLists 1

namespace TraceScan

variable (r : Request) (w : RegularWitness) (side : Bool) (s : PTm 1) (v : TraceScan)

def source : ScanReference 1 := ⟨v.reference,v.length,v.arg,one,v.classes,one⟩

def cuts : CutScan :=
  let a := sampleParametersAt r w one s one v.coordinates one
  let M := (querySpan r w.projection.span).N
  let ℓ := factorModulus side a.q a.p
  ⟨v.coordinates,v.terms,v.real,v.imag,
    v.lists.reference v.source a ℓ M v.real v.imag v.terms,
    v.lists.retained v.source a ℓ M v.real v.imag v.terms⟩

def bounds :=
  let a := sampleParametersAt r w one s one v.coordinates one
  let S := (v.cuts r w side s).source
  le one v.coordinates ⋏ le v.coordinates (pw (a.k+cutoffCoordinate*a.b) (a.k*a.f)) ⋏
    le (S.width*v.classes*v.coordinates) (sampleCount r w*s) ⋏
    v.reference.moments v.length v.arg (succ a.ρ) (pw a.b (a.k*a.f)) a.cost v.classes

def tests :=
  let a := sampleParametersAt r w one s one v.coordinates one
  let M := (querySpan r w.projection.span).N
  let ℓ := factorModulus side a.q a.p
  let S := (v.cuts r w side s).source
  v.bounds r w side s ⋏ RetainedTables.terms S a M v.real v.imag v.terms ⋏
    v.lists.tests v.source a ℓ M v.real v.imag v.terms (levelMetric cutoffCoordinate)

theorem local_metric (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) r.N) :
    let a := sampleParametersAt r w one s one v.coordinates one
    [r.supplyGuard r.tailOrder] ⊢[PRAAx] a.latticeMetric (levelMetric cutoffCoordinate) := by
  intro a
  have order := level_metric (Γ := [r.supplyGuard r.tailOrder]) cutoffCoordinate
  have base := frame_base_of_supply r r.tailOrder hN
  have hf : a.f = fullCount (num 18480) cutoffCoordinate := by
    change fullCount r.movingInputs.leftModulus cutoffCoordinate = _
    rw [query_modulus r]
  unfold PairedDiscriminants.MomentParameters.latticeMetric
  rw [hf]
  exact .andI order.andE₁ (.andI order.andE₂.andE₁ (.andI order.andE₂.andE₂ base.andE₂.andE₁))

theorem ready (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) r.N)
    (h : [r.supplyGuard r.tailOrder] ⊢[PRAAx] v.bounds r w side s) :
    let a := sampleParametersAt r w one s one v.coordinates one
    let S := (v.cuts r w side s).source
    [r.supplyGuard r.tailOrder] ⊢[PRAAx] (a.counted S).localParameters.ready (identityMat s) := by
  intro a S
  have clocks := moment_clocks_of_supply r r.tailOrder hN one s one a.B v.coordinates one
  have price := (frame_bound_of_supply r r.tailOrder hN a.B s v.coordinates).impE h.andE₂.andE₁
  have count := le_congr (.eqRefl _) (sample_identity r w one s one v.coordinates one hN) h.andE₂.andE₂.andE₁
  have dim := ((coordinate_price_of_supply r r.tailOrder v.coordinates zero).impE h.andE₂.andE₁).impE
    (by ipra_le!)
  have width := v.lists.width_pos (Γ := [r.supplyGuard r.tailOrder]) v.source a
    (factorModulus side a.q a.p) (querySpan r w.projection.span).N v.real v.imag v.terms
  refine (a.counted S).local_ready clocks price
    (Common.one_le_mul _ _ width h.andE₂.andE₂.andE₂.andE₁) h.andE₁ count (le_trans ?_ dim)
  unfold scale
  ipra_rw [pw_zero,Common.mul_one_right]
  exact le_congr (Common.mul_one_right _) (.eqRefl _)
    (mul_le_mul_left _ (pw_one_le (Common.one_le_of_pos (fact_pos _)) _))

theorem prices (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) r.N)
    (h : [r.supplyGuard r.tailOrder] ⊢[PRAAx] v.tests r w side s) :
    [r.supplyGuard r.tailOrder] ⊢[PRAAx] cutPrices r w side s (v.cuts r w side s) := by
  let a := sampleParametersAt r w one s one v.coordinates one
  let M := (querySpan r w.projection.span).N
  let ℓ := factorModulus side a.q a.p
  have width := v.lists.width_pos (Γ := [r.supplyGuard r.tailOrder]) v.source a ℓ M v.real v.imag v.terms
  have diagrams := v.lists.diagrams v.source a ℓ M v.real v.imag v.terms (v.ready r w side s hN h.andE₁)
    (v.local_metric r w s hN) h.andE₂.andE₂
  have b := h.andE₁.andE₂
  exact .andI b.andE₁ (.andI b.andE₂.andE₁
    (.andI (.andI width b.andE₂.andE₂) (.andI h.andE₂.andE₁ diagrams)))

#print axioms local_metric
#print axioms ready
#print axioms prices

end TraceScan

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
