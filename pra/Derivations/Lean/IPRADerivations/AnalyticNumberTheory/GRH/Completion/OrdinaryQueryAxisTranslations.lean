import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianFilteredTranslation
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryAxisEntries

/-! # Ordinary projection estimates independent of the retained seeds

The kernel of a lifted seed ideal is a symmetric idempotent supported
on the active axis. Thus one translation estimate on that axis works
for every possible seed choice, with no rank assumption. -/

set_option autoImplicit false
set_option maxHeartbeats 2350000
set_option maxRecDepth 30000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open Simultaneous (permutation factorModulus)
open GaussianMatrixEnergy (retainedTranslations unitaryEntries secondMoment)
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

def translationLevel (side : Bool) :=
  let e := querySpan r w.projection.span
  let U := pointAction (permutation true)
  let u := pairT e.N e.args
  let x := sampleParameters e e.q
  let y := sampleParameters e e.p
  let z := factorModulus side x y
  let b := base r.movingInputs cutoffCoordinate (movingOrder r.tailOrder)
  let E := rawFamily side test U (T side)
  let d := rawData W e.N s u (t side) e.args z
  let J := Simultaneous.Samples.length keep e.q e.p e.d e.f x y
  rationalLE (multiply (natCode (pw b (num 30))) (secondMoment E s e.N d)) (natCode (J*s)) ⋏
    unitaryEntries (T side) keep s e.q e.p e.d e.f (t side) x y ⋏
    retainedTranslations side U (T side) keep W e.N s e.q e.p e.d e.f b u (t side) x y

theorem translation_congr (side : Bool) {Γ : List (Fm PTm 1)} {Z : PTm 1}
    (eq : Γ ⊢[PRAAx] W ≐ Z) (h : Γ ⊢[PRAAx] translationLevel r w W s T t side) :
    Γ ⊢[PRAAx] translationLevel r w Z s T t side := by
  dsimp only [translationLevel] at h ⊢
  ipra_rw [eq] at h using [RationalArgmin.subst_rationalLE,RationalArithmetic.subst_multiply,
    GaussianMatrixEnergy.subst_secondMoment,RationalProjectedEnergy.ProjectionData.subst_rawData,
    GaussianMatrixEnergy.subst_retainedTranslations]
  exact h

#print axioms translation_congr

theorem errors_of_translations (side : Bool)
    (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) r.N)
    (h : [r.supplyGuard r.tailOrder] ⊢[PRAAx] translationLevel r w W s T t side) :
    [r.supplyGuard r.tailOrder] ⊢[PRAAx] axisErrors r w v W s T t side := by
  let p := (onGroup r w).projection
  let e := p.span
  let L := v.extend e
  let K := (withSeeds r w L).projection
  have fields := query_fields r w hN
  have hq := fields.andE₁.andE₁
  have hp := fields.andE₂.andE₁
  have ky := keep_zero (rank (nearRank cutoffCoordinate)) (sourceRank cutoffCoordinate) e.f hp
  refine .andI h.andE₁ (.andI h.andE₂.andE₁ ?_)
  cases side
  · exact K.second.filtered_defectBounds hq hp ky h.andE₂.andE₂
      (p.second.support_right v.Y v.k e.d e.f hq hp)
      (p.second.fromSeeds_central L.Y L.k e.d e.f hq hp)
      (p.second.fromSeeds_idempotent L.Y L.k e.d e.f hq hp)
  exact K.first.filtered_defectBounds hq hp ky h.andE₂.andE₂
    (p.first.support_left v.W v.j e.d e.f hq hp)
    (p.first.fromSeeds_central L.W L.j e.d e.f hq hp)
    (p.first.fromSeeds_idempotent L.W L.j e.d e.f hq hp)

def translationTests :=
  let B := axisModels reference T
  let u := axisArgs r w a s t
  let estimates := translationLevel r w W s B u true ⋏ translationLevel r w W s B u false ⋏
    gramEntries r w W s B u
  if reference then estimates else le one (s*two) ⋏ estimates

theorem entries_of_translations (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) r.N)
    (h : [r.supplyGuard r.tailOrder] ⊢[PRAAx] translationTests r w reference a W s T t) :
    [r.supplyGuard r.tailOrder] ⊢[PRAAx] axisEntryTests r w v reference a W s T t := by
  let B := axisModels reference T
  let u := axisArgs r w a s t
  have first := errors_of_translations r w v W s B u true hN
  have second := errors_of_translations r w v W s B u false hN
  cases reference
  · have e := h.andE₂
    exact .andI h.andE₁ (.andI (first e.andE₁) (.andI (second e.andE₂.andE₁) e.andE₂.andE₂))
  exact .andI (first h.andE₁) (.andI (second h.andE₂.andE₁) h.andE₂.andE₂)

theorem gaussian_of_translations (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) r.N)
    (h : [r.supplyGuard r.tailOrder] ⊢[PRAAx] translationTests r w reference a W s T t) :
    [r.supplyGuard r.tailOrder] ⊢[PRAAx] gaussianTests r w v reference a W s
      (axisModels reference T) (axisArgs r w a s t) :=
  gaussian_of_axes r w v reference a W s T t (axes_of_entries r w v reference a W s T t hN
    (entries_of_translations r w v reference a W s T t hN h))

#print axioms errors_of_translations
#print axioms gaussian_of_translations

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
