import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryPhaseRemainder
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRatePrimeSuffices

/-! # The signed prime comparison at the two computed precisions -/

set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 45000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open GaussianWitness (forGrid)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open RHEndpointUnit (cutoff)
open TerminalGainArchCofinal (level)
open TerminalGainCofinalSource (data)
open TerminalRateAccount (primeOnly remainder_of_prime demand)
open TerminalRateClearing (denominator)

def signedPrimeAt (M y : PTm 1) : Prop :=
  let r := (supplied y).actual cutoff y
  let c := phaseSchedule M r
  [r.supplyGuard r.tailOrder] ⊢[PRAAx] primeOnly r.movingInputs (movingOrder r.tailOrder)
    (succ M) c.mesh c.horizon

theorem phase_of_signed_prime {M y : PTm 1} (h : signedPrimeAt M y) : phaseEstimate M y := by
  let u := forGrid M
  let r := (supplied y).actual cutoff y
  let Γ := [r.supplyGuard r.tailOrder]
  let S := r.movingInputs
  let t := movingOrder r.tailOrder
  let x := cutoffCoordinate
  let D := fieldDiscriminant S
  let B := succ M
  let o := data S x t B (level S x t D)
  let w := (u.denominatorProjection r (u.phaseTable r) (u.gridDivisor r)).orbit
  let z := w.directChart S t D
  let d := demand z o (w.selectedRank S t D) (denominator S x t B)
  have right : S.rightModulus = one := by
    simp only [S,Request.movingInputs,NearRowsBlockGrid.liftInputs,Request.queryPairedSource,
      NearRowsBlockGrid.lift,SignedGammaWindowSelection.Grid.scalarAt,one,PTm.subst_succ,PTm.subst_zero]
  have disc := field_of_supply r r.tailOrder (le_add_left _ _)
  have src := r.supply_sources r.tailOrder
  have places : Γ ⊢[PRAAx] le (cutoffWithPlaces S t) x :=
    le_trans (le_add_right _ _) (le_trans (le_add_right _ _) Prf.hyp0.andE₂.andE₂)
  have clock := TerminalGainArchSharedClock.paid S x t D (succ d) (z.extent o)
    src.andE₁ src.andE₂ places
  exact remainder_of_prime S t B D (phaseSchedule M r).mesh (phaseSchedule M r).horizon
    (query_modulus r) right src Prf.hyp0.andE₂.andE₂ Prf.hyp0.andE₂.andE₁ (Common.one_le_succ _)
    (.andI disc.andE₁ disc.andE₂.andE₁) clock.andE₁ clock.andE₂.andE₁ h

theorem rh_of_signed_primes {M N : PTm 1}
    (h : signedPrimeAt M cutoff) (k : signedPrimeAt N (two*cutoff)) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Riemann.RiemannIPRA.RH :=
  rh_of_phase_estimates (phase_of_signed_prime h) (phase_of_signed_prime k)

#print axioms phase_of_signed_prime
#print axioms rh_of_signed_primes

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
