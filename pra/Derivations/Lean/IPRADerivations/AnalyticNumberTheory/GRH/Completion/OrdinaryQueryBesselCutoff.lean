import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalMomentScales
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryBesselMoments

/-! # The ordinary cutoff with the true middle order

The link and mixed contributions now use the same parameters as
the frame moments. The remaining approximation test is entrywise
on the full group, with precision determined by its sample index. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 32000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open Simultaneous (factorModulus permutation)
open GaussianMatrixEnergy (differences differenceData levelRadius secondMoment retainedTranslations
  unitaryEntries)
open GaussianRationalSyntheticBounds (natCode natCode_congr)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open PairedDiscriminants (scale_frame)
open RationalArgmin (rationalLE rationalLE_congr)
open RationalArithmetic (add multiply)
open RationalProjectedEnergy.Regular (pointAction)
open RationalProjectedEnergy.ProjectionData (rawFamily rawData)
open SpreadRamifiedIndex (RegularWitness)
open SpreadSplit.Bessel.Rows (keep test)

variable (r : Request) (w : RegularWitness)

def samplePrices (side : Bool) (s : PTm 1) (c : AxisCut) :=
  let a := sampleParametersAt r w one s one c.coordinates one
  let ℓ := factorModulus side a.q a.p
  let m := a.k*a.f
  le a.C (pw (a.k+cutoffCoordinate*a.b) m) ⋏
    rationalLE (multiply (natCode (a.divisor*pw ℓ (two*m))) c.links)
      (natCode (pw a.b (two*m)*a.amount)) ⋏
    rationalLE (multiply (natCode (pw a.b m)) c.mixed) (natCode a.identityAmount)

def sampleCut (side : Bool) (X : PTm 2) (s x : PTm 1) (c : AxisCut) :=
  let e := querySpan r w.projection.span
  samplePrices r w side s c ⋏
    rationalLE (secondMoment c.family s e.N c.arg) (add c.links c.mixed) ⋏
    levelRadius (differences X c.family) s e.N (differenceData s x c.arg)
      one (cutoffPrecision r w s)

theorem cutoff_of_sample (side : Bool) (X : PTm 2) (s x : PTm 1) (c : AxisCut)
    (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) r.N)
    (h : [r.supplyGuard r.tailOrder] ⊢[PRAAx] sampleCut r w side X s x c) :
    [r.supplyGuard r.tailOrder] ⊢[PRAAx] cutoffEstimates r side X c.family
      (querySpan r w.projection.span).N s x c.arg (sampleCount r w) c.coordinates c.links c.mixed := by
  have e := sample_count r w one s one c.coordinates one hN
  have z := sample_identity r w one s one c.coordinates one hN
  have fees := h.andE₁
  unfold samplePrices at fees
  ipra_rcases fees as ⟨coord,main,pairs⟩
  exact .andI coord (.andI h.andE₂.andE₁ (.andI (scale_frame e main)
    (.andI (rationalLE_congr (.eqRefl _) (natCode_congr z.eqSymm) pairs)
      (sample_gap r w X c.family s x c.arg hN h.andE₂.andE₂))))

variable (W s : PTm 1) (T : Bool → PTm 2) (t : Bool → PTm 1)

def sampleLevel (side : Bool) (c : AxisCut) :=
  let e := querySpan r w.projection.span
  let U := pointAction (permutation true)
  let u := pairT e.N e.args
  let x := sampleParameters e e.q
  let y := sampleParameters e e.p
  let z := factorModulus side x y
  let b := (sampleParametersAt r w one s one c.coordinates one).b
  let E := rawFamily side test U (T side)
  let d := rawData W e.N s u (t side) e.args z
  sampleCut r w side E s d c ⋏
    unitaryEntries (T side) keep s e.q e.p e.d e.f (t side) x y ⋏
    retainedTranslations side U (T side) keep W e.N s e.q e.p e.d e.f b u (t side) x y

theorem translations_of_sample (side : Bool) (c : AxisCut)
    (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) r.N)
    (h : [r.supplyGuard r.tailOrder] ⊢[PRAAx] sampleLevel r w W s T t side c) :
    [r.supplyGuard r.tailOrder] ⊢[PRAAx] translationLevel r w W s T t side :=
  translations_of_cutoff r w W s T t side c hN
    (.andI (cutoff_of_sample r w side _ _ _ c hN h.andE₁) h.andE₂)

#print axioms cutoff_of_sample
#print axioms translations_of_sample

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
