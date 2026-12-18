import IPRADerivations.Analysis.LinearAlgebra.Gram.GaussianFilledScans
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryIdentityRows
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryReferenceScans

/-! # The ordinary Gaussian tests from individual cut estimates

Use one real and one imaginary list of term estimates per prime.
The two geometric scans of each list share the same reference
normalization. The ordinary window pays for the frame bound, and
the cardinality bound uses the actual number of samples. -/

set_option autoImplicit false
set_option maxHeartbeats 2700000
set_option maxRecDepth 36000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open Simultaneous (factorModulus permutation)
open GaussianMatrixEnergy (KeyedTerms differences differenceData levelRadius retainedTranslations
  unitaryEntries)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open PairedDiscriminants (Cut RetainedTables ScanReference)
open RationalProjectedEnergy.Regular (pointAction)
open RationalProjectedEnergy.ProjectionData (rawFamily rawData)
open SpreadRamifiedIndex (RegularWitness)
open SpreadSplit.Bessel.Rows (keep test)

structure CutScan where
  coordinates : PTm 1
  terms : KeyedTerms 1
  real : Cut 2
  imag : Cut 2
  source : ScanReference 1
  rows : RetainedTables 1

variable (r : Request) (w : RegularWitness)

def cutPrices (side : Bool) (s : PTm 1) (v : CutScan) :=
  let e := querySpan r w.projection.span
  let a := sampleParametersAt r w one s one v.coordinates one
  let ℓ := factorModulus side a.q a.p
  let S := v.source
  le v.coordinates (pw (a.k+cutoffCoordinate*a.b) (a.k*a.f)) ⋏
    le (S.width*S.classes*v.coordinates) (sampleCount r w*s) ⋏
    (S.atCost a).valid a ⋏
    RetainedTables.terms S a e.N v.real v.imag v.terms ⋏
    v.rows.diagrams S a ℓ e.N v.real v.imag v.terms

theorem reference_of_cuts (side : Bool) (s : PTm 1) (v : CutScan)
    (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) r.N)
    (h : [r.supplyGuard r.tailOrder] ⊢[PRAAx] cutPrices r w side s v) :
    let a := sampleParametersAt r w one s one v.coordinates one
    [r.supplyGuard r.tailOrder] ⊢[PRAAx] referencePrices r w side s v.coordinates v.terms
      (v.source.atCost a) (v.rows.filled a v.real v.imag v.terms).tables := by
  intro a
  have clocks := moment_clocks_of_supply r r.tailOrder hN one s one a.B v.coordinates one
  have paid := (frame_bound_of_supply r r.tailOrder hN a.B s v.coordinates).impE h.andE₁
  have cap := le_congr (.eqRefl _) (sample_identity r w one s one v.coordinates one hN) h.andE₂.andE₁
  exact .andI h.andE₁ (.andI h.andE₂.andE₂.andE₁
    (v.rows.filled_checks v.source a (factorModulus side a.q a.p)
      (querySpan r w.projection.span).N v.real v.imag v.terms clocks paid cap
      h.andE₂.andE₂.andE₂.andE₁ h.andE₂.andE₂.andE₂.andE₂))

variable (W s : PTm 1) (T : Bool → PTm 2) (t : Bool → PTm 1)

def cutLevel (side : Bool) (v : CutScan) :=
  let e := querySpan r w.projection.span
  let U := pointAction (permutation true)
  let x := sampleParameters e e.q
  let y := sampleParameters e e.p
  let z := factorModulus side x y
  let b := (sampleParametersAt r w one s one v.coordinates one).b
  let E := rawFamily side test U (T side)
  let u := pairT e.N e.args
  let d := rawData W e.N s u (t side) e.args z
  cutPrices r w side s v ⋏
    levelRadius (differences E v.terms.family) s e.N (differenceData s d (v.terms.arg s))
      one (cutoffPrecision r w s) ⋏
    unitaryEntries (T side) keep s e.q e.p e.d e.f (t side) x y ⋏
    retainedTranslations side U (T side) keep W e.N s e.q e.p e.d e.f b u (t side) x y

theorem translations_of_cuts (side : Bool) (v : CutScan)
    (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) r.N)
    (h : [r.supplyGuard r.tailOrder] ⊢[PRAAx] cutLevel r w W s T t side v) :
    [r.supplyGuard r.tailOrder] ⊢[PRAAx] translationLevel r w W s T t side :=
  translations_of_reference r w W s T t side v.coordinates v.terms _ _ hN
    (.andI (reference_of_cuts r w side s v hN h.andE₁) h.andE₂)

variable (reference : Bool) (a : PTm 1) (v : Bool → CutScan)

def cutTests :=
  let B := identityModels reference T
  let u := identityArgs r w a s t
  let tests := cutLevel r w W s B u true (v true) ⋏ cutLevel r w W s B u false (v false)
  if reference then tests else le one (s*two) ⋏ tests

theorem gaussian_of_cuts (seeds : SeedPair)
    (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) r.N)
    (h : [r.supplyGuard r.tailOrder] ⊢[PRAAx] cutTests r w W s T t reference a v) :
    [r.supplyGuard r.tailOrder] ⊢[PRAAx] gaussianTests r w seeds reference a W s
      (identityModels reference T) (identityArgs r w a s t) := by
  have run (side : Bool) := translations_of_cuts r w W s (identityModels reference T)
    (identityArgs r w a s t) side (v side) hN
  apply gaussian_of_identity r w seeds reference a W s T t hN
  cases reference
  · exact .andI h.andE₁ (.andI (run true h.andE₂.andE₁) (run false h.andE₂.andE₂))
  exact .andI (run true h.andE₁) (run false h.andE₂)

#print axioms reference_of_cuts
#print axioms translations_of_cuts
#print axioms gaussian_of_cuts

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
