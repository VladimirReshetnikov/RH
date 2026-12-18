import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianMomentCutoff
import IPRADerivations.Combinatorics.WeightedTests.SpreadLinkMeet
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryFrameBound
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryMomentClocks
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryIdentityRows

/-! # Paying for the ordinary Gaussian cutoff

Use the frame estimate with the actual number of retained samples.
The unipotent multiplier stays on the left of the link comparison.
This avoids any counting assumption on the retained subgroup. -/

set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 33000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open Simultaneous (factorModulus permutation)
open GaussianMatrixEnergy (differences differenceData secondMoment cutoff_moment retainedTranslations unitaryEntries)
open GaussianRationalSyntheticBounds (natCode)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open RationalArgmin (rationalLE)
open RationalArithmetic (add multiply)
open RationalProjectedEnergy.Regular (pointAction)
open RationalProjectedEnergy.ProjectionData (rawFamily rawData)
open SpreadLinkFilling (meet_price)
open SpreadLinkRatio (unipotent)
open SpreadRamifiedIndex (RegularWitness)
open SpreadSplit.Bessel.Rows (keep test)
open TerminalJoinNearBound (base)

variable (r : Request) (w : RegularWitness)
  (W s : PTm 1) (T : Bool → PTm 2) (t : Bool → PTm 1)

def cutoffEstimates (side : Bool) (X Y : PTm 2) (N s x y J C L P : PTm 1) :=
  let a := momentParameters r r.tailOrder one s one J C one
  let ℓ := factorModulus side a.q a.p
  let V := a.divisor*unipotent a.level a.f a.ρ a.k
  let m := a.k*a.f
  let I := natCode (J*s)
  le C (pw (a.k+cutoffCoordinate*a.b) m) ⋏
    rationalLE (secondMoment Y s N y) (add L P) ⋏
    rationalLE (multiply (natCode (V*pw ℓ (two*m))) L) (natCode (pw a.b (two*m)*a.amount)) ⋏
    rationalLE (multiply (natCode (pw a.b m)) P) I ⋏
    rationalLE (multiply (natCode (pw a.b (num 40)))
      (secondMoment (differences X Y) s N (differenceData s x y))) I

theorem mass_of_cutoff (side : Bool) (X Y : PTm 2) (N s x y J C L P : PTm 1)
    (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) r.N)
    (h : [r.supplyGuard r.tailOrder] ⊢[PRAAx] cutoffEstimates r side X Y N s x y J C L P) :
    let b := base r.movingInputs cutoffCoordinate (movingOrder r.tailOrder)
    [r.supplyGuard r.tailOrder] ⊢[PRAAx] rationalLE (multiply (natCode (pw b (num 30)))
      (secondMoment X s N x)) (natCode (J*s)) := by
  have bounds := (clocks_of_supply r r.tailOrder hN).andE₁.andE₁
  have frame := (frame_bound_of_supply r r.tailOrder hN J s C).impE h.andE₁
  have paid := meet_price side bounds frame.andE₁ frame.andE₂
  ipra_rcases paid as ⟨hb,wide,hℓ,hv,hm,price⟩
  ipra_rcases h.andE₂ as ⟨split,main,pairs,gap⟩
  exact cutoff_moment hb wide hℓ hv hm price split main pairs gap

structure AxisCut where
  family : PTm 2
  arg : PTm 1
  coordinates : PTm 1
  links : PTm 1
  mixed : PTm 1

def cutoffLevel (side : Bool) (c : AxisCut) :=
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
  cutoffEstimates r side E c.family e.N s d c.arg J c.coordinates c.links c.mixed ⋏
    unitaryEntries (T side) keep s e.q e.p e.d e.f (t side) x y ⋏
    retainedTranslations side U (T side) keep W e.N s e.q e.p e.d e.f b u (t side) x y

theorem translations_of_cutoff (side : Bool) (c : AxisCut)
    (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) r.N)
    (h : [r.supplyGuard r.tailOrder] ⊢[PRAAx] cutoffLevel r w W s T t side c) :
    [r.supplyGuard r.tailOrder] ⊢[PRAAx] translationLevel r w W s T t side :=
  .andI (mass_of_cutoff r side _ _ _ _ _ _ _ _ _ _ hN h.andE₁) h.andE₂

#print axioms mass_of_cutoff
#print axioms translations_of_cutoff

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
