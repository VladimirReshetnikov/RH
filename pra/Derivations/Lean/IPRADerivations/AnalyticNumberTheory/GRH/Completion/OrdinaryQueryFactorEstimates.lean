import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryPrincipalEstimates
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalDeterminantFactorsEstimates
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalDeterminantJetPrice

/-! Use one list of rational factors for both the local inequalities and the archimedean estimate. The actual determinant denominator fixes the horizon, including cancellations between entries. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open RHEndpointUnit (cutoff)
open TerminalContext (Uses close)
open TerminalModelGuard (theory maximal)
open TerminalModelNumerals (Generated)
open TerminalRateAccount (prepend)
open TerminalDeterminantProduct (clearing correction principalRows factorCaps factorPrices
  principal_of_factor_prices jetTests principal_of_jets)
open TerminalGainCofinalSource (data)
open TerminalJoinNearBound (rankFraction)
open TerminalSourceCredit (count)
open RationalPrimeValuation (nonzero)
open RationalSupMetric (numeratorOf denominatorOf)
open RationalMonicSplitPlaceComparison (diagonal nonzeroEntries)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open GaussianRationalMetric (bounded)
open RationalGaussianEmbedding (embed)
open TerminalRateCeiling (under)
open TerminalRateClearing (denominator exact_scale)

variable {Γ : List (Fm PTm 1)}

structure PricedFactors where
  entries : PTm 1
  size : PTm 1
  upper : PTm 1
  lower : PTm 1
  valuations : ZB
  prices : ZB

def PricedFactors.norm (f : PricedFactors) :=
  determinant (diagonal f.entries f.size) f.size

variable (a : Request) (t B : PTm 1) (f : PricedFactors) (R : ZB)
  (A h r v : PTm 1) (arch allowance : ZT 1)

def factorEstimates :=
  let s := a.movingInputs
  let T := movingOrder t
  let z := principalData a t B
  let extra := succ (denominatorOf f.norm)
  let u := monus v r
  let D := denominator s cutoffCoordinate T B
  rankFraction s cutoffCoordinate T r v ⋏
    nonzeroEntries f.entries f.size ⋏
    principalRows z f.valuations (correction z A u R) A h r f.entries f.size (count z+extra) ⋏
    factorCaps f.entries f.upper f.lower f.size ⋏
    factorPrices f.prices f.upper f.lower (var 0) D f.size ⋏
    zle (f.prices.sum f.size (var 0)) (ZT.ofNat h*arch) ⋏
    jetTests s T B (fieldDiscriminant s) A h r v u R extra arch allowance

theorem principal_of_factors
    (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) a.N) :
    let z := principalData a t B
    [factorEstimates a t B f R A h r v arch allowance,le one B,a.supplyGuard t] ⊢[PRAAx]
      principalEstimates a t B (correction z A (monus v r) R) f.norm A h r v
        (zabs (numeratorOf f.norm)) (denominatorOf f.norm) arch := by
  intro z
  let s := a.movingInputs
  let T := movingOrder t
  let extra := succ (denominatorOf f.norm)
  let u := monus v r
  let Δ := [factorEstimates a t B f R A h r v arch allowance,le one B,a.supplyGuard t]
  have input : Δ ⊢[PRAAx] factorEstimates a t B f R A h r v arch allowance := Prf.hyp0
  dsimp only [factorEstimates] at input
  ipra_rcases input as ⟨fit,hs,rows,caps,rates,pay,jets⟩
  have src := a.supply_sources t
  have places := a.supply_large t
  have pos : Δ ⊢[PRAAx] le one B := Prf.hyp1
  have hd := (exact_scale s cutoffCoordinate T B src.andE₁.wk.wk src.andE₂.wk.wk places.wk.wk pos).andE₁
  have det := principal_of_factor_prices z f.valuations (correction z A u R) f.prices
    A h r f.entries f.size (count z+extra) f.upper f.lower (var 0) _ arch hd hs rows caps rates pay
  have bounds := field_of_supply a t hN
  have limits := Prf.andI bounds.andE₁ bounds.andE₂.andE₁
  have far := (prime_of_supply a t B hN).andE₂.andE₂.andE₂.andE₁
  have level : [a.supplyGuard t] ⊢[PRAAx] a.supplyGuard t := Prf.hyp0
  have net := principal_of_jets s T B (fieldDiscriminant s) A h r v u R extra arch allowance
    (query_modulus a) src.wk.wk level.andE₂.andE₂.wk.wk level.andE₂.andE₁.wk.wk
    pos limits.wk.wk far.wk.wk jets
  ipra_rcases det as ⟨nz,loc,cap,rate⟩
  exact .andI nz (.andI fit (.andI loc (.andI cap (.andI rate net))))

def pricedFactors (y : PTm 1) : Prop :=
  let a := (ordinary y).actual cutoff y
  ∀ (M : PRAModel) (x : M.V), Generated M x → dominates M x →
    M.tm.Holds (a.cofinalGuard a.tailOrder) ![x] →
    ∃ (B : PTm 1) (f : PricedFactors) (R : ZB) (A h r v : PTm 1) (arch allowance : ZT 1),
      le one B ∈ theory M x ∧
      le one (clearing (principalData a a.tailOrder B) A*h*r) ∈ theory M x ∧
      factorEstimates a a.tailOrder B f R A h r v arch allowance ∈ theory M x

theorem norms_of_factors (y : PTm 1) (h : pricedFactors y) : principalNorms y := by
  intro M x gen dom guard
  let a := (ordinary y).actual cutoff y
  obtain ⟨B,f,R,A,d,r,v,arch,allowance,pos,rep,est⟩ := h M x gen dom guard
  have use := prepend est (prepend pos (prepend (dom.ordinary_supply y)
    (by simp [Uses] : Uses (theory M x) [])))
  have pay := principal_of_factors a a.tailOrder B f R A d r v arch allowance (le_add_left _ _)
  exact ⟨B,_,f.norm,A,d,r,v,_,_,arch,pos,rep,close (maximal M x) use pay⟩

theorem rh_of_priced_factors_at_cutoff (h : pricedFactors cutoff) : RHDerivable :=
  rh_of_principal_norms_at_cutoff (norms_of_factors _ h)

theorem rh_of_priced_factors (first : pricedFactors cutoff) (_second : pricedFactors (two*cutoff)) :
    RHDerivable := rh_of_priced_factors_at_cutoff first

#print axioms principal_of_factors
#print axioms norms_of_factors
#print axioms rh_of_priced_factors_at_cutoff
#print axioms rh_of_priced_factors

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
