import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeNormTransfer
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateHeckeBareInputs

/-! # Price a lift correction by its rational norm

A product of correction factors in a degree-g field can be priced
by a single norm. The real price and all finite charges are taken
before division by g. The reserve pays the full difference column.
Besides the ordinary transfer of the stack, only one additional
rounding unit is spent, before division by g. -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 32000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateHeckeBudget.AggregateInputs

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.Analysis.RationalFinitePart (part finiteRow)
open LeanProofs.IPRA.Analysis.RationalLogarithmRate (under)
open LeanProofs.IPRA.Analysis.RationalSupMetric (numeratorOf denominatorOf)
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open FinalLevelPlaceCount (fullCount)
open FinalLevelTargetPower (levelPower)
open NearRowsCofinal (cutoffCoordinate)
open PrimeRemainderAdmissibleRanks (auxiliaryRank)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open SignedPrimeHeight (Scale bound norm_transfer norm_allowance)
open TerminalDeterminantProduct (localBounds)
open TerminalEmbeddingSource (fees)
open TerminalGainArchCofinal (level)
open TerminalGainCofinalSource (data)
open TerminalGainCopies (copies)
open TerminalGainWeight (size)
open TerminalLocalHeight (Chart)
open TerminalRateAccount (schedule)
open TerminalRateClearing (denominator)
open TerminalRateDirection (amount)
open private mesh_bounds from IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateHeckeTransfer

variable {Γ : List (Fm PTm 1)} (d : AggregateInputs)

def normReserve (m N g : PTm 1) (R : ZB) :=
  size (R + -copies (fees d.rows one m) g) N (var 0)

def normClock (s : Inputs) (t B D v : PTm 1) (z : Chart) (M L N g : PTm 1) (R : ZB) (ζ : ZT 1) :=
  let x := cutoffCoordinate
  let o := data s x t B (level s x t D)
  let K := denominator s x t B
  let E := levelPower (fullCount s.leftModulus x)
  let T := fact o.far*E*fact L
  let V := scale o z K E M L
  let β := budget K T o.lifts o.rank (TerminalAmountReserve.level s x t B)
  let Δ := amount s x t B D M L
  let h := lift T o.placeCount o.lifts o.base o.far (auxiliaryRank x) o.rank β Δ
  let a := (finiteRow d.M d.u N K).sum o.lifts (var 0)
  bound V (ZT.ofNat g*a+ζ) R
    (ZT.ofNat g*(ZT.ofNat v*(ZT.ofNat o.lifts*h-ZT.ofNat T))-ZT.ofNat T)

theorem weighted_of_norm (s : Inputs) (t B D r v : PTm 1) (z : Chart) (g q : PTm 1)
    (R : ZB) (ζ : ZT 1) (hg : Γ ⊢[PRAAx] le one g)
    (hd : Γ ⊢[PRAAx] le one z.degree) (hc : Γ ⊢[PRAAx] le one z.clearing) :
    let x := cutoffCoordinate
    let p := level s x t D
    let o := data s x t B p
    let K := denominator s x t B
    let N := z.extent o
    let Z := d.normReserve o.lifts N g R
    let I := d.bareAt N K Z
    let y := reserveChart z (d.models.extra s t B o z v I)
    let c := schedule s x t B p D r y
    (Γ ⊢[PRAAx] le one K) → (Γ ⊢[PRAAx] le two p) →
    (Γ ⊢[PRAAx] under (zabs (numeratorOf (part N q))) (denominatorOf (part N q)) K ζ) →
    (Γ ⊢[PRAAx] localBounds (copies (fees d.rows one o.lifts) g) R q z.clearing N (var 0)) →
    (Γ ⊢[PRAAx] d.normClock s t B D v z c.mesh c.horizon N g R ζ) →
    (Γ ⊢[PRAAx] d.models.weighted s t B D r z v I) := by
  intro x p o K N Z I y c hK hp arch places price
  let A := d.models.inverse s t B z I
  let G := algebraicFamily s x t B z
  have extra : Γ ⊢[PRAAx] le (two*Z) c.mesh := padded_mesh s x t B p D r v Z z A G
    d.models.H.count hK hd hp
  have sizePaid := le_trans (le_congr (one_mul Z) (.eqRefl _)
    (mul_le_mul_right Z Common.one_le_two)) extra
  have clock := mesh_bounds s x t B p D r y hK
  let V := scale o z K (levelPower (fullCount s.leftModulus x)) c.mesh c.horizon
  exact norm_transfer (s := V) (M := c.mesh) (L := c.horizon) rfl rfl hK clock.andE₁
    clock.andE₂.andE₁ hg arch places (norm_allowance hc sizePaid) price

#print axioms weighted_of_norm

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateHeckeBudget.AggregateInputs
