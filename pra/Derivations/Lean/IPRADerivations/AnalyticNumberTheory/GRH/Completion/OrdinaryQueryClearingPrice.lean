import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalCyclicLogarithm
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryClassPrice
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryCosetGram

/-! # A class price expressed in terms of the coset clearing alone -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 42000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.GaussianWitness

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open RationalGaussianEmbedding (exact_bound)
open RationalLogarithmRate (under under_cyclic_cap)
open RationalRepresentations (represents_self)
open RationalSupMetric (numeratorOf denominatorOf)
open TerminalGainArchCofinal (level)

variable (u : GaussianWitness) (r : Request) (b : ZT 1)

def clearingRate :=
  let c := (u.cosetSource r).clearing r
  under (zabs (numeratorOf c)) (denominatorOf c) one b

def clearingPrice :=
  let S := r.movingInputs
  let t := movingOrder r.tailOrder
  let D := fieldDiscriminant S
  let o := TerminalGainCofinalSource.data S cutoffCoordinate t (succ u.data.M) (level S cutoffCoordinate t D)
  (u.cosetProjection r).classPrice S t D (ZT.ofNat two*b+ZT.ofNat (two*o.placeCount))

theorem measured_of_clearing (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) r.N)
    (h : [r.supplyGuard r.tailOrder] ⊢[PRAAx] u.clearingRate r b)
    (pay : [r.supplyGuard r.tailOrder] ⊢[PRAAx] u.clearingPrice r b) :
    [r.supplyGuard r.tailOrder] ⊢[PRAAx] u.measuredTest r := by
  let S := r.movingInputs
  let t := movingOrder r.tailOrder
  let D := fieldDiscriminant S
  let o := TerminalGainCofinalSource.data S cutoffCoordinate t (succ u.data.M) (level S cutoffCoordinate t D)
  have disc := field_of_supply r r.tailOrder hN
  have rate := under_cyclic_cap o.placeCount h
  exact (u.cosetProjection r).measured_of_class S t D (query_modulus r)
    (r.supply_sources r.tailOrder) Prf.hyp0.andE₂.andE₂ Prf.hyp0.andE₂.andE₁
    (.andI disc.andE₁ disc.andE₂.andE₁) (u.coset_orbit_data r hN) (u.coset_input_cap r hN)
    (exact_bound rate.andE₁.andE₂ (represents_self (u.cosetCap r))) rate pay

#print axioms measured_of_clearing

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.GaussianWitness
