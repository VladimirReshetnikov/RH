import IPRADerivations.Analysis.LinearAlgebra.Gram.GaussianReferenceScans
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryBesselPairs

/-! # The ordinary translation test with a common reference table

The ordinary prime window supplies the comparison scales for both
directions. Only the reference moments, projections and retained
row tests remain in the finite scan part of the estimate. -/

set_option autoImplicit false
set_option maxHeartbeats 2150000
set_option maxRecDepth 31000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open Simultaneous (factorModulus permutation)
open GaussianMatrixEnergy (KeyedTerms differences differenceData levelRadius retainedTranslations
  unitaryEntries)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open PairedDiscriminants (CoordinateTables ScanReference)
open RationalProjectedEnergy.Regular (pointAction)
open RationalProjectedEnergy.ProjectionData (rawFamily rawData)
open SpreadLinkFilling (meet_price)
open SpreadRamifiedIndex (RegularWitness)
open SpreadSplit.Bessel.Rows (keep test)

variable (r : Request) (w : RegularWitness)

def referencePrices (side : Bool) (s C : PTm 1) (p : KeyedTerms 1)
    (S : ScanReference 1) (u : CoordinateTables 1) :=
  let e := querySpan r w.projection.span
  let a := sampleParametersAt r w one s one C one
  let ℓ := factorModulus side a.q a.p
  le C (pw (a.k+cutoffCoordinate*a.b) (a.k*a.f)) ⋏ S.valid a ⋏ u.checks S a ℓ e.N p

theorem keyed_of_reference (side : Bool) (s C : PTm 1) (p : KeyedTerms 1)
    (S : ScanReference 1) (u : CoordinateTables 1)
    (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) r.N)
    (h : [r.supplyGuard r.tailOrder] ⊢[PRAAx] referencePrices r w side s C p S u) :
    let e := querySpan r w.projection.span
    let a := sampleParametersAt r w one s one C one
    let ℓ := factorModulus side a.q a.p
    [r.supplyGuard r.tailOrder] ⊢[PRAAx] keyedPrices r w side s C p (u.scans S a ℓ e.N p) := by
  intro e a ℓ
  have clocks := moment_clocks_of_supply r r.tailOrder hN one s one a.B C one
  have frame := (frame_bound_of_supply r r.tailOrder hN a.B s C).impE h.andE₁
  have hl := (meet_price side clocks.andE₁.andE₁ frame.andE₁ frame.andE₂).andE₂.andE₂.andE₁
  exact .andI h.andE₁ (u.costs S a ℓ e.N p clocks frame hl h.andE₂.andE₁ h.andE₂.andE₂)

variable (W s : PTm 1) (T : Bool → PTm 2) (t : Bool → PTm 1)

def referenceLevel (side : Bool) (C : PTm 1) (p : KeyedTerms 1)
    (S : ScanReference 1) (u : CoordinateTables 1) :=
  let e := querySpan r w.projection.span
  let U := pointAction (permutation true)
  let x := sampleParameters e e.q
  let y := sampleParameters e e.p
  let z := factorModulus side x y
  let b := (sampleParametersAt r w one s one C one).b
  let E := rawFamily side test U (T side)
  let d := rawData W e.N s (pairT e.N e.args) (t side) e.args z
  referencePrices r w side s C p S u ⋏
    levelRadius (differences E p.family) s e.N (differenceData s d (p.arg s))
      one (cutoffPrecision r w s) ⋏
    unitaryEntries (T side) keep s e.q e.p e.d e.f (t side) x y ⋏
    retainedTranslations side U (T side) keep W e.N s e.q e.p e.d e.f b
      (pairT e.N e.args) (t side) x y

theorem translations_of_reference (side : Bool) (C : PTm 1) (p : KeyedTerms 1)
    (S : ScanReference 1) (u : CoordinateTables 1)
    (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) r.N)
    (h : [r.supplyGuard r.tailOrder] ⊢[PRAAx] referenceLevel r w W s T t side C p S u) :
    [r.supplyGuard r.tailOrder] ⊢[PRAAx] translationLevel r w W s T t side :=
  translations_of_scans r w W s T t side C p _ hN
    (.andI (keyed_of_reference r w side s C p S u hN h.andE₁) h.andE₂)

#print axioms keyed_of_reference
#print axioms translations_of_reference

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
