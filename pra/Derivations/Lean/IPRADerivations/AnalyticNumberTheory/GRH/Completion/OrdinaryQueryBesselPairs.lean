import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalMomentCoordinates
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianKeyedMoment
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianCoordinateCutoff
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryBesselMoments

/-! # Ordinary moment estimates from the pair scans

The cutoff is a finite list of matrix contributions at each group
element. Its approximation is checked before grouping. The
grouping itself supplies both sides of the moment split. -/

set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 33000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open Simultaneous (factorModulus permutation)
open GaussianMatrixEnergy (KeyedTerms KeyedScans differences differenceData levelRadius
  retainedTranslations unitaryEntries secondMoment coordinate_cutoff)
open GaussianRationalSyntheticBounds (natCode natCode_congr)
open RationalArgmin (rationalLE rationalLE_congr)
open RationalArithmetic (multiply)
open SpreadLinkFilling (meet_price)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open RationalProjectedEnergy.Regular (pointAction)
open RationalProjectedEnergy.ProjectionData (rawFamily rawData)
open SpreadRamifiedIndex (RegularWitness)
open SpreadSplit.Bessel.Rows (keep test)

variable (r : Request) (w : RegularWitness)

def keyedPrices (side : Bool) (s C : PTm 1) (p : KeyedTerms 1) (v : KeyedScans 1) :=
  let e := querySpan r w.projection.span
  let a := sampleParametersAt r w one s one C one
  let ℓ := factorModulus side a.q a.p
  let m := a.k*a.f
  le C (pw (a.k+cutoffCoordinate*a.b) m) ⋏
    p.checks v e.N s (a.upperDivisor*pw ℓ (two*m)) (pw a.b (two*m)*a.upperAmount)
      (pw a.b m) a.identityAmount

theorem mass_of_scans (side : Bool) (X : PTm 2) (s x C : PTm 1)
    (p : KeyedTerms 1) (v : KeyedScans 1)
    (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) r.N)
    (h : [r.supplyGuard r.tailOrder] ⊢[PRAAx] keyedPrices r w side s C p v)
    (approx : [r.supplyGuard r.tailOrder] ⊢[PRAAx] levelRadius (differences X p.family) s
      (querySpan r w.projection.span).N (differenceData s x (p.arg s)) one (cutoffPrecision r w s)) :
    let e := querySpan r w.projection.span
    let a := sampleParametersAt r w one s one C one
    [r.supplyGuard r.tailOrder] ⊢[PRAAx] rationalLE (multiply (natCode (pw a.b (num 30)))
      (secondMoment X s e.N x)) (natCode (sampleCount r w*s)) := by
  intro e a
  have costs := p.costs h.andE₂
  have gap := sample_gap r w X p.family s x (p.arg s) hN approx
  have eq := natCode_congr (sample_identity r w one s one C one hN)
  have clocks := moment_clocks_of_supply r r.tailOrder hN one s one a.B C one
  have bounds := clocks.andE₁.andE₁
  have frame := a.upper_price clocks
  ipra_rcases meet_price side bounds frame.andE₁ frame.andE₂ as ⟨hb,wide,hℓ,_,hm,_⟩
  exact rationalLE_congr (.eqRefl _) eq.eqSymm
    (coordinate_cutoff hb wide hℓ frame.andE₁ hm frame.andE₂
      (p.split e.N s) costs.andE₁ costs.andE₂ (rationalLE_congr (.eqRefl _) eq gap))

variable (W s : PTm 1) (T : Bool → PTm 2) (t : Bool → PTm 1)

def keyedLevel (side : Bool) (C : PTm 1) (p : KeyedTerms 1) (v : KeyedScans 1) :=
  let e := querySpan r w.projection.span
  let U := pointAction (permutation true)
  let u := pairT e.N e.args
  let x := sampleParameters e e.q
  let y := sampleParameters e e.p
  let z := factorModulus side x y
  let b := (sampleParametersAt r w one s one C one).b
  let E := rawFamily side test U (T side)
  let d := rawData W e.N s u (t side) e.args z
  keyedPrices r w side s C p v ⋏
    levelRadius (differences E p.family) s e.N (differenceData s d (p.arg s))
      one (cutoffPrecision r w s) ⋏
    unitaryEntries (T side) keep s e.q e.p e.d e.f (t side) x y ⋏
    retainedTranslations side U (T side) keep W e.N s e.q e.p e.d e.f b u (t side) x y

theorem translations_of_scans (side : Bool) (C : PTm 1) (p : KeyedTerms 1) (v : KeyedScans 1)
    (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) r.N)
    (h : [r.supplyGuard r.tailOrder] ⊢[PRAAx] keyedLevel r w W s T t side C p v) :
    [r.supplyGuard r.tailOrder] ⊢[PRAAx] translationLevel r w W s T t side :=
  .andI (mass_of_scans r w side _ s _ C p v hN h.andE₁ h.andE₂.andE₁) h.andE₂.andE₂

#print axioms mass_of_scans
#print axioms translations_of_scans

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
