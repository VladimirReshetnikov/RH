import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryIntegralOrbit
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryPrimeRemainder

/-! # The ordinary determinant test with a prescribed denominator

The logarithm is evaluated on the integer product of the group order
and the chosen denominator. The prime remainder uses the actual mesh
and horizon after generating the regular orbit from this basis. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 48000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.GaussianWitness

open_ipra
open LeanProofs.IPRA.Analysis
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open RationalGaussianEmbedding (exact_bound)
open RationalLogarithmRate (under under_normalize under_cyclic_cap)
open RationalRepresentations (represents_self)
open TerminalGainArchCofinal (level)
open TerminalRateAccount (schedule remainderAt class_of_remainder)

variable (u : GaussianWitness) (r : Request) (A d : PTm 1)

def denominatorMeasured :=
  let S := r.movingInputs
  let t := movingOrder r.tailOrder
  let D := fieldDiscriminant S
  let w := (u.denominatorProjection r A d).orbit
  w.directVolumeTest S t D (w.sourceVolume S t D)

def denominatorPrice (b : ZT 1) :=
  let S := r.movingInputs
  let t := movingOrder r.tailOrder
  let D := fieldDiscriminant S
  let o := TerminalGainCofinalSource.data S cutoffCoordinate t (succ u.data.M) (level S cutoffCoordinate t D)
  (u.denominatorProjection r A d).classPrice S t D (ZT.ofNat two*b+ZT.ofNat (two*o.placeCount))

theorem measured_of_denominator (b : ZT 1) (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) r.N)
    (h : [r.supplyGuard r.tailOrder] ⊢[PRAAx] u.denominatorTests r A d)
    (rate : [r.supplyGuard r.tailOrder] ⊢[PRAAx] under ((querySpan r u.data.projection.span).N*d) one one b)
    (pay : [r.supplyGuard r.tailOrder] ⊢[PRAAx] u.denominatorPrice r A d b) :
    [r.supplyGuard r.tailOrder] ⊢[PRAAx] u.denominatorMeasured r A d := by
  let S := r.movingInputs
  let t := movingOrder r.tailOrder
  let D := fieldDiscriminant S
  let o := TerminalGainCofinalSource.data S cutoffCoordinate t (succ u.data.M) (level S cutoffCoordinate t D)
  have disc := field_of_supply r r.tailOrder hN
  have cap := under_cyclic_cap o.placeCount (under_normalize rate)
  exact (u.denominatorProjection r A d).measured_of_class S t D (query_modulus r)
    (r.supply_sources r.tailOrder) Prf.hyp0.andE₂.andE₂ Prf.hyp0.andE₂.andE₁
    (.andI disc.andE₁ disc.andE₂.andE₁) (u.orbit_of_denominator r A d hN h)
    (u.denominator_input_cap r A d hN h)
    (exact_bound cap.andE₁.andE₂ (represents_self (u.denominatorCap r d))) cap pay

def denominatorRemainder :=
  let S := r.movingInputs
  let t := movingOrder r.tailOrder
  let D := fieldDiscriminant S
  let x := cutoffCoordinate
  let B := succ u.data.M
  let p := level S x t D
  let w := (u.denominatorProjection r A d).orbit
  let c := schedule S x t B p D (w.selectedRank S t D) (w.directChart S t D)
  remainderAt S t B D c.mesh c.horizon

theorem measured_of_denominator_remainder (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) r.N)
    (h : [r.supplyGuard r.tailOrder] ⊢[PRAAx] u.denominatorTests r A d)
    (rate : let S := r.movingInputs
            let t := movingOrder r.tailOrder
            let x := cutoffCoordinate
            let o := TerminalGainCofinalSource.data S x t (succ u.data.M) (level S x t (fieldDiscriminant S))
            [r.supplyGuard r.tailOrder] ⊢[PRAAx] under ((querySpan r u.data.projection.span).N*d)
              one one (clearingBudget o.placeCount (x*o.base)))
    (rem : [r.supplyGuard r.tailOrder] ⊢[PRAAx] u.denominatorRemainder r A d) :
    [r.supplyGuard r.tailOrder] ⊢[PRAAx] u.denominatorMeasured r A d := by
  let S := r.movingInputs
  let t := movingOrder r.tailOrder
  let D := fieldDiscriminant S
  let x := cutoffCoordinate
  let B := succ u.data.M
  let o := TerminalGainCofinalSource.data S x t B (level S x t D)
  let w := (u.denominatorProjection r A d).orbit
  have right : r.movingInputs.rightModulus = one := by
    simp only [Request.movingInputs,NearRowsBlockGrid.liftInputs,Request.queryPairedSource,
      NearRowsBlockGrid.lift,SignedGammaWindowSelection.Grid.scalarAt,one,PTm.subst_succ,PTm.subst_zero]
  have disc := field_of_supply r r.tailOrder hN
  have rank := query_rank_bounds r (u.denominatorProjection r A d) hN (u.orbit_of_denominator r A d hN h)
  apply u.measured_of_denominator r A d (clearingBudget o.placeCount (x*o.base)) hN h rate
  exact class_of_remainder S t B D (w.selectedRank S t D) w.frame.trace.columns (w.directChart S t D)
    _ (query_modulus r) right (r.supply_sources r.tailOrder) Prf.hyp0.andE₂.andE₂
    Prf.hyp0.andE₂.andE₁ (Common.one_le_succ _) (.andI disc.andE₁ disc.andE₂.andE₁) rank
    (Common.monus_le_self _ _) (clearing_budget _ _) rem

def denominatorOrbit :=
  let S := r.movingInputs
  (u.denominatorProjection r A d).orbit.directFinal S (movingOrder r.tailOrder) (fieldDiscriminant S)

theorem check_denominator_orbit (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) r.N)
    (h : [r.supplyGuard r.tailOrder] ⊢[PRAAx] u.denominatorTests r A d)
    (m : [r.supplyGuard r.tailOrder] ⊢[PRAAx] u.denominatorMeasured r A d) :
    [r.supplyGuard r.tailOrder] ⊢[PRAAx] orbitCheck r (u.denominatorOrbit r A d) := by
  let a := u.denominatorProjection r A d
  have orbit := u.orbit_of_denominator r A d hN h
  have rank := query_rank_bounds r a hN orbit
  have disc := field_of_supply r r.tailOrder hN
  exact a.direct_checked _ _ _ (query_modulus r) (r.supply_sources r.tailOrder)
    Prf.hyp0.andE₂.andE₂ Prf.hyp0.andE₂.andE₁ (.andI disc.andE₁ disc.andE₂.andE₁) orbit
    (a.orbit.direct_product_of_source _ _ _ rank m)

#print axioms measured_of_denominator
#print axioms measured_of_denominator_remainder
#print axioms check_denominator_orbit

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.GaussianWitness
