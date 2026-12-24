import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateDiagramProduct
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateDiagramSize
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateDirectionBalance

/-! # One factorial product for all three blocks of the short column

The factorial product and total length use only the shape data.
Changing the logarithmic mesh therefore changes the integer prices
without changing the factors to which those prices are applied. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 26000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateDiagramRows

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open FinalLevelPlaceCount (fullCount)
open FinalLevelTargetPower (levelPower)
open GammaEulerMesh (factorial_positive)
open PrimeRemainderAdmissibleRanks (auxiliaryRank)
open PrimeRemainderCofinalPlaces (totalPlaceCount)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open PrimeRemainderPlaceWeights (offWeight)
open Products (fact)
open RationalLogarithmRate (productCost productCost_congr productCost_mono productCost_mul)
open TerminalGainArchChain (lifts pack)
open TerminalGainArchCofinal (level)
open TerminalGainArchDiagramPrograms (rows input)
open TerminalGainArchRowReserve (finalRank)
open TerminalGainCofinalSource (data)
open TerminalRateDirection (periodAt)
open TerminalRateDirectionBalance (diagram)

variable {Γ : List (Fm PTm 1)}

def factorialProduct (s : Inputs) (x t : PTm 1) :=
  let z := data s x t one zero
  let u := length z.places
  let c := totalPlaceCount x
  let f := fullCount s.leftModulus x
  let r := auxiliaryRank x
  let w := offWeight x z.far z.base
  let block (e h : Bool) (H : PTm 1) :=
    factorials e h z.lifts H z.rank r (x*z.base) z.base w
  block true false c*block false true u*block false false (monus f (c+u))

def factorialSum (s : Inputs) (x t M L : PTm 1) :=
  let z := data s x t one zero
  let u := length z.places
  let c := totalPlaceCount x
  let f := fullCount s.leftModulus x
  let r := auxiliaryRank x
  let y := input z.rank r (x*z.base) z.base (offWeight x z.far z.base)
  let block (e h : Bool) (H : PTm 1) :=
    ap2 (sumF (lifts (rows e h))) z.lifts (pack H z.rank r M L one zero y)
  block true false c+block false true u+block false false (monus f (c+u))

def boxes (s : Inputs) (x t : PTm 1) := total s x t one zero zero zero

theorem factors (s : Inputs) (x t B D M L : PTm 1) (hm : Γ ⊢[PRAAx] le one M) :
    let z := data s x t B (level s x t D)
    let k := z.rank
    let r := auxiliaryRank x
    let m := z.lifts
    let f := fullCount s.leftModulus x
    let b := z.base
    let w := offWeight x z.far b
    let E := levelPower f
    let V := periodAt s x t D M L
    (Γ ⊢[PRAAx] le (totalPlaceCount x+length z.places) f) →
    (Γ ⊢[PRAAx] guards m k r (x*b) b w) →
    (Γ ⊢[PRAAx] le (M*succ (fact (pw b two))) L) →
    (Γ ⊢[PRAAx] productCost (factorialProduct s x t) (diagram s x t B D M L)
      (factorialSum s x t M L) (boxes s x t) E V M (fact L) (f*m*finalRank k m r)) := by
  intro z k r m f b w E V portion ok fit
  let y := input k r (x*b) b w
  let c := totalPlaceCount x
  let u := length z.places
  let v := monus f (c+u)
  let T := finalRank k m r
  have hd := Common.one_le_mul _ _ hm (factorial_positive L)
  have row (e h : Bool) (H : PTm 1) := block_cost e h m H k r (x*b) b w M L E V hm ok fit
  have all := productCost_mul hd (productCost_mul hd (row true false c) (row false true u))
    (row false false v)
  have same (e h : Bool) (H : PTm 1) := lengths_independent (Γ := Γ) (rows e h) m H k r M L y
  have count : Γ ⊢[PRAAx] le (m*(c*T)+m*(u*T)+m*(v*T)) (f*m*T) := by
    have partition : Γ ⊢[PRAAx] f ≐ c+u+v := eq_add_of_le portion
    ipra_le! with [congrMul partition (.eqRefl (m*T))]
  exact productCost_mono hd count (productCost_congr (.eqRefl _) (.eqRefl _) (.eqRefl _)
    (congrAdd (congrAdd (same true false c) (same false true u)) (same false false v)) all)

#print axioms factors

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateDiagramRows
