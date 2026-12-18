import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryClearingPrice
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateCenteredPayment

/-! # A clearing bound and a prime estimate for each ordinary query

Only the observation parameters of the prime estimate depend on the
selected columns. The clearing budget reserves one unit per place
for the cyclic column estimate. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 42000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open RHEndpointUnit (cutoff)
open TerminalGainArchCofinal (level)
open TerminalRateAccount (schedule remainderAt class_of_remainder)

namespace GaussianWitness

def clearingBudget (f a : PTm 1) := ZT.ofNat (num 50*f*a) - ZT.ofNat f

theorem clearing_budget {Γ : List (Fm PTm 1)} (f a : PTm 1) :
    Γ ⊢[PRAAx] zle (ZT.ofNat two*clearingBudget f a + ZT.ofNat (two*f))
      (ZT.ofNat (num 100*f*a)) := by
  unfold clearingBudget
  ipra_zle 0

variable (u : GaussianWitness) (r : Request)

def remainderTest :=
  let S := r.movingInputs
  let t := movingOrder r.tailOrder
  let D := fieldDiscriminant S
  let x := cutoffCoordinate
  let B := succ u.data.M
  let p := level S x t D
  let o := TerminalGainCofinalSource.data S x t B p
  let w := (u.cosetProjection r).orbit
  let c := schedule S x t B p D (w.selectedRank S t D) (w.directChart S t D)
  u.clearingRate r (clearingBudget o.placeCount (x*o.base)) ⋏ remainderAt S t B D c.mesh c.horizon

theorem measured_of_remainder (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) r.N)
    (h : [r.supplyGuard r.tailOrder] ⊢[PRAAx] u.remainderTest r) :
    [r.supplyGuard r.tailOrder] ⊢[PRAAx] u.measuredTest r := by
  let S := r.movingInputs
  let t := movingOrder r.tailOrder
  let D := fieldDiscriminant S
  let x := cutoffCoordinate
  let B := succ u.data.M
  let o := TerminalGainCofinalSource.data S x t B (level S x t D)
  let w := (u.cosetProjection r).orbit
  have right : r.movingInputs.rightModulus = one := by
    simp only [Request.movingInputs,NearRowsBlockGrid.liftInputs,Request.queryPairedSource,
      NearRowsBlockGrid.lift,SignedGammaWindowSelection.Grid.scalarAt,one,PTm.subst_succ,PTm.subst_zero]
  have disc := field_of_supply r r.tailOrder hN
  have rank := query_rank_bounds r (u.cosetProjection r) hN (u.coset_orbit_data r hN)
  apply u.measured_of_clearing r (clearingBudget o.placeCount (x*o.base)) hN h.andE₁
  exact class_of_remainder S t B D (w.selectedRank S t D) w.frame.trace.columns (w.directChart S t D)
    _ (query_modulus r) right (r.supply_sources r.tailOrder) Prf.hyp0.andE₂.andE₂
    Prf.hyp0.andE₂.andE₁ (Common.one_le_succ _) (.andI disc.andE₁ disc.andE₂.andE₁) rank
    (Common.monus_le_self _ _) (clearing_budget _ _) h.andE₂

def remainderAtQuery (y : PTm 1) : Prop :=
  let R := (supplied y).actual cutoff y
  [R.supplyGuard R.tailOrder] ⊢[PRAAx] u.remainderTest R

#print axioms clearing_budget
#print axioms measured_of_remainder

end GaussianWitness

theorem rh_of_query_remainders (u v : GaussianWitness)
    (h : u.remainderAtQuery cutoff) (k : v.remainderAtQuery (two*cutoff)) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Riemann.RiemannIPRA.RH :=
  rh_of_measured_cosets u v (u.measured_of_remainder _ (le_add_left _ _) h)
    (v.measured_of_remainder _ (le_add_left _ _) k)

#print axioms rh_of_query_remainders

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
