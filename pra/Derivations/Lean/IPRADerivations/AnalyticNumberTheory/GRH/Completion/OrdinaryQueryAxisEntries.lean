import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianRetainedErrors
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianRetainedGramEntries
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryRetainedGram

/-! # Ordinary Gram and rotation tests from square matrix entries

On the sampled subgroup only, test the entries of I − Tᵢ* Tᵢ and
Tᵢ C₁ − Cᵢ, where C is the compressed permutation action. Keep the
second moment of all retained raw errors as an aggregate. -/

set_option autoImplicit false
set_option maxHeartbeats 1950000
set_option maxRecDepth 29000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Simultaneous
  (permutation factorModulus)
open GaussianMatrixEnergy (retainedGramEntries retained_of_entries unitaryEntries secondMoment)
open GaussianRationalSyntheticBounds (natCode)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open PrimeRemainderAdmissibleRanks (nearRank)
open RationalArgmin (rationalLE)
open RationalArithmetic (multiply)
open RationalProjectedEnergy.Regular (pointAction)
open RationalProjectedEnergy.ProjectionData (rawFamily rawData)
open SpreadBesselScale (sourceRank)
open SpreadLinkChosenPrime (rank)
open SpreadRamifiedIndex (RegularWitness)
open SpreadSplit.Bessel.Rows (keep keep_zero test)
open TerminalJoinNearBound (base)

variable (r : Request) (w : RegularWitness) (v : SeedPair) (reference : Bool)
  (a W s : PTm 1) (T : Bool → PTm 2) (t : Bool → PTm 1)

def gramEntries :=
  let e := querySpan r w.projection.span
  let b := base r.movingInputs cutoffCoordinate (movingOrder r.tailOrder)
  retainedGramEntries (pointAction (permutation true)) (T true) keep W e.N s e.q e.p e.d e.f b
    (pairT e.N e.args) (t true) (sampleParameters e e.q) (sampleParameters e e.p)

def axisErrors (side : Bool) :=
  let e := querySpan r w.projection.span
  let D := gaussianFilter r (w.gaussian s) v side
  let U := pointAction (permutation true)
  let u := pairT e.N e.args
  let x := sampleParameters e e.q
  let y := sampleParameters e e.p
  let z := factorModulus side x y
  let b := base r.movingInputs cutoffCoordinate (movingOrder r.tailOrder)
  let E := rawFamily side test U (T side)
  let d := rawData W e.N s u (t side) e.args z
  rationalLE (multiply (natCode (pw b (num 30))) (secondMoment E s e.N d))
    (natCode (D.subgroupSize*s)) ⋏
    unitaryEntries (T side) keep s e.q e.p e.d e.f (t side) x y ⋏
    D.defectBounds side test U (T side) W e.N s e.N b u (t side) e.args z

theorem measurements_of_entries (side : Bool)
    (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) r.N)
    (h : [r.supplyGuard r.tailOrder] ⊢[PRAAx] axisErrors r w v W s T t side) :
    [r.supplyGuard r.tailOrder] ⊢[PRAAx] gaussianMeasurements r w v W s T t side := by
  let e := querySpan r w.projection.span
  let K := (withSeeds r w (v.extend e)).projection
  let P := if side then K.first else K.second
  have fields := query_fields r w hN
  have hq := fields.andE₁.andE₁
  have hp := fields.andE₂.andE₁
  have ky := keep_zero (rank (nearRank cutoffCoordinate)) (sourceRank cutoffCoordinate) e.f hp
  exact .andI h.andE₁ (.andI (P.filtered_unitaryBounds hq hp ky h.andE₂.andE₁) h.andE₂.andE₂)

def axisEntryTests :=
  let B := axisModels reference T
  let u := axisArgs r w a s t
  let estimates := axisErrors r w v W s B u true ⋏ axisErrors r w v W s B u false ⋏
    gramEntries r w W s B u
  if reference then estimates else le one (s*two) ⋏ estimates

theorem axes_of_entries (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) r.N)
    (h : [r.supplyGuard r.tailOrder] ⊢[PRAAx] axisEntryTests r w v reference a W s T t) :
    [r.supplyGuard r.tailOrder] ⊢[PRAAx] axisTests r w v reference a W s T t := by
  let B := axisModels reference T
  let u := axisArgs r w a s t
  have first := measurements_of_entries r w v W s B u true hN
  have second := measurements_of_entries r w v W s B u false hN
  have gram := gram_of_retained r w v W s B u hN
  cases reference
  · have e := h.andE₂
    exact .andI h.andE₁ (.andI (first e.andE₁) (.andI (second e.andE₂.andE₁)
      (gram (retained_of_entries e.andE₂.andE₂))))
  exact .andI (first h.andE₁) (.andI (second h.andE₂.andE₁)
    (gram (retained_of_entries h.andE₂.andE₂)))

#print axioms measurements_of_entries
#print axioms axes_of_entries

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
