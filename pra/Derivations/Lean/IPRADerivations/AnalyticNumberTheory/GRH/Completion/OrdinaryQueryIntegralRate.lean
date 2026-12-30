import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalNaturalLogarithm
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryGridSize
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryIntegralSource
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryPrimeRemainder

/-! # Price of clearing the centered grid for an ordinary query

The simultaneous group order and the denominator of the full repeated
grid cost at most the weight base per place. This is below the column
budget even with the cyclic adjustment. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 40000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.GaussianWitness

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Simultaneous (grid_scale_positive)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_of_eq')
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open PrimeRemainderAdmissibleRanks (nearRank)
open RationalCenteredFrame (gridDenominator)
open RationalLogarithmRate (under under_dyadic under_normalize)
open RationalSupMetric (numeratorOf denominatorOf)
open SpreadBesselScale (sourceRank)
open SpreadDualVolume (dimension upper)
open SpreadLinkChosenPrime (rank)
open SpreadLinkFilling (interval)
open TerminalGainArchCofinal (level)

private theorem budget {Γ : List (Fm PTm 1)} {b c x : PTm 1}
    (hb : Γ ⊢[PRAAx] le one b) (hx : Γ ⊢[PRAAx] le one x) :
    Γ ⊢[PRAAx] zle (ZT.ofNat (b*c)) (clearingBudget c (x*b)) := by
  have cap : Γ ⊢[PRAAx] le (b*c+c) (num 50*c*(x*b)) := by
    ipra_le! with [mul_le_mul_left c hb,mul_le_mul_left (num 50*c*b) hx]
  unfold clearingBudget
  ipra_zle sl cap

variable (u : GaussianWitness) (r : Request)

theorem grid_scale_bounds (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) r.N) :
    let S := r.movingInputs
    let t := movingOrder r.tailOrder
    let x := cutoffCoordinate
    let o := TerminalGainCofinalSource.data S x t (succ u.data.M) (level S x t (fieldDiscriminant S))
    let e := querySpan r u.data.projection.span
    let g := rank (nearRank x)
    let k := sourceRank x
    let R := pw e.q (pred (upper g k*e.f)) * pw e.p (pred (upper g k*e.f))
    let d := gridDenominator e.q e.p R
    [r.supplyGuard r.tailOrder] ⊢[PRAAx] le one x ⋏ le one o.base ⋏ le one (e.N*d) ⋏
      le (e.N*d) (pw two (o.base*o.placeCount)) := by
  intro S t x o e g k R d
  have src := r.supply_sources r.tailOrder
  have six : [r.supplyGuard r.tailOrder] ⊢[PRAAx] dvd (num 6) r.movingInputs.leftModulus := by
    rw [query_modulus]
    exact dvd_of_eq' (w := num 3080) (Common.succ_pos (num 5)) (by ipra_ring)
  have sizes := OrdinaryQueryGridSize.cofinal r.movingInputs x t src.andE₁ src.andE₂
    (r.supply_large r.tailOrder) six
  ipra_rcases sizes as ⟨hx,far,width,height,hd,hdf,hf⟩
  rw [query_modulus r] at hdf hf
  have link := link_with_fields r r.tailOrder (piStep S) (rootScale S) hN
    (le_add_right _ _) (Common.one_le_succ _)
  have win : [r.supplyGuard r.tailOrder] ⊢[PRAAx] interval o.base e.q ⋏ interval o.base e.p :=
    link.andE₂.andE₁.andE₂.andE₂.andE₂.andE₂.andE₂
  have fields := query_fields r u.data hN
  have hq := fields.andE₁.andE₁
  have hp := fields.andE₂.andE₁
  have shape : [r.supplyGuard r.tailOrder] ⊢[PRAAx] e.d ≐ dimension g k := add_comm _ _
  have pos : [r.supplyGuard r.tailOrder] ⊢[PRAAx] le one (e.N*d) :=
    grid_scale_positive e.d e.f (pred (upper g k*e.f)) hq hp
  have db := le_congr (.eqRefl _) shape.eqSymm hd
  have df := le_congr shape.eqSymm (.eqRefl _) hdf
  have cap := OrdinaryQueryGridSize.scale hq hp win.andE₁.andE₂ win.andE₂.andE₂ far width height
    shape db df hf
  have read : [r.supplyGuard r.tailOrder] ⊢[PRAAx] e.f ≐ o.placeCount :=
    period_places r r.tailOrder (succ u.data.M) (level S x t (fieldDiscriminant S))
  have hb := le_trans (pw_one_le (le_trans Common.one_le_two far) _) width
  have upper := le_congr (.eqRefl _) (congrAp2 powF (congrMul (.eqRefl o.base) read)
    (.eqRefl two)) cap
  exact .andI hx (.andI hb (.andI pos upper))

theorem integer_rate (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) r.N) :
    let S := r.movingInputs
    let t := movingOrder r.tailOrder
    let x := cutoffCoordinate
    let o := TerminalGainCofinalSource.data S x t (succ u.data.M) (level S x t (fieldDiscriminant S))
    let e := querySpan r u.data.projection.span
    let g := rank (nearRank x)
    let k := sourceRank x
    let R := pw e.q (pred (upper g k*e.f)) * pw e.p (pred (upper g k*e.f))
    let d := gridDenominator e.q e.p R
    [r.supplyGuard r.tailOrder] ⊢[PRAAx] under (e.N*d) one one (clearingBudget o.placeCount (x*o.base)) := by
  intro S t x o e g k R d
  ipra_rcases u.grid_scale_bounds r hN as ⟨hx,hb,pos,cap⟩
  exact under_dyadic pos cap (budget hb hx)

theorem integer_scale_rate (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) r.N) :
    let S := r.movingInputs
    let t := movingOrder r.tailOrder
    let x := cutoffCoordinate
    let o := TerminalGainCofinalSource.data S x t (succ u.data.M) (level S x t (fieldDiscriminant S))
    let e := querySpan r u.data.projection.span
    let g := rank (nearRank x)
    let k := sourceRank x
    let R := pw e.q (pred (upper g k*e.f)) * pw e.p (pred (upper g k*e.f))
    let d := gridDenominator e.q e.p R
    let c := u.integerScale r d
    [r.supplyGuard r.tailOrder] ⊢[PRAAx] under (zabs (numeratorOf c)) (denominatorOf c) one
      (clearingBudget o.placeCount (x*o.base)) :=
  under_normalize (u.integer_rate r hN)

#print axioms grid_scale_bounds
#print axioms integer_rate
#print axioms integer_scale_rate

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.GaussianWitness
