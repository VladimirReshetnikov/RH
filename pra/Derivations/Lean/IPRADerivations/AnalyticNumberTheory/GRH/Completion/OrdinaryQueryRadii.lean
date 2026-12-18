import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryBoundedInput
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryCosetRoom
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryReflectedCaps
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexReflectedRadii

/-! # Ordinary query with the field, sampled matrices and a product bound

The orbit supplies the rank interval and positivity of the price
scale. The decoded table gives both address ranges, and the two
chosen fractions determine the logarithm precision. -/

set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 46000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open SpreadRamifiedIndex (RegularWitness)
open TerminalLatticeSample (fieldInput)
open TerminalRateAccount (Radii)
open TerminalRateClearing (exact_scale)

variable (r : Request) (w : RegularWitness) (b : Radii) (U C : PTm 1)

def pricedOrbit :=
  let S := r.movingInputs
  let t := movingOrder r.tailOrder
  let D := fieldDiscriminant S
  let y := w.decoded S t D
  GaussianWitness.quotedOrbit r (y.pricedReflection S t D b U C) (y.reflectedOrder S t D b U C)

def reflectedPriceTests :=
  let S := r.movingInputs
  let t := movingOrder r.tailOrder
  let D := fieldDiscriminant S
  fieldInput w.orbit.profile w.frame.cut (w.orbit.selectedRank S t D) ⋏
    (w.decoded S t D).reflectionTests S t D b U C

theorem check_priced_orbit (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) r.N)
    (hq : [r.supplyGuard r.tailOrder] ⊢[PRAAx] le two w.projection.span.q)
    (hp : [r.supplyGuard r.tailOrder] ⊢[PRAAx] le two w.projection.span.p)
    (orbit : [r.supplyGuard r.tailOrder] ⊢[PRAAx] w.orbit.orbitData r.movingInputs
      (movingOrder r.tailOrder) (fieldDiscriminant r.movingInputs))
    (h : [r.supplyGuard r.tailOrder] ⊢[PRAAx] reflectedPriceTests r w b U C) :
    [r.supplyGuard r.tailOrder] ⊢[PRAAx] orbitCheck r (pricedOrbit r w b U C) := by
  let S := r.movingInputs
  let t := movingOrder r.tailOrder
  let D := fieldDiscriminant S
  let y := w.decoded S t D
  let k := y.reflectedOrder S t D b U C
  let v := y.withRadii S t b k
  have base : [r.supplyGuard r.tailOrder] ⊢[PRAAx] y.orbit.orbitData S t D :=
    (w.decoded_orbit S t D).symm ▸ orbit
  have source : [r.supplyGuard r.tailOrder] ⊢[PRAAx] v.orbit.orbitData S t D :=
    (y.radii_orbit S t D b k).symm ▸ base
  have field := (w.decoded_field S t D).symm ▸ h.andE₁
  have addr := w.decoded_addresses S t D (query_rank_bounds r w hN orbit)
  have src := r.supply_sources r.tailOrder
  have hd := (exact_scale S cutoffCoordinate t y.M src.andE₁ src.andE₂
    Prf.hyp0.andE₁.andE₂ base.andE₁.andE₁).andE₁
  have hf := query_place_positive r hN
  rw [← query_modulus r] at hf
  have rest := y.remainder_of_reflection S t D b U C hf hd h.andE₂
  have frame := h.andE₂.andE₂.andE₁
  have caps := reflected_caps r v k U C hN hq hp source field addr frame rest
  exact GaussianWitness.check_quoted_orbit r (v.reflected S t D k U C) k hN hq hp
    (reflected_orbit r v k U C source) caps

#print axioms check_priced_orbit

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
