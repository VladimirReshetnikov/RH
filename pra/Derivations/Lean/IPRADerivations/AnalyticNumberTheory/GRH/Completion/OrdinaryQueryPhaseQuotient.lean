import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalIntegralDivisor
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryOutsideDivisor
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryPhaseRanks

/-! # The phase determinant after division by the outside primes

The multiplier still uses only the primes inside the far cutoff.
Even after division, the local inequalities retain the residual
Gram order at all primes. -/

set_option autoImplicit false
set_option maxHeartbeats 5600000
set_option maxRecDepth 62500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.GaussianWitness

open_ipra

open LeanProofs.IPRA.Analysis
open GaussianRationalSyntheticBounds (natCode)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open Primes (prime)
open RationalDivision (divide)
open RationalMeasuredLattice (integral_divisor_floor residual)
open RationalPrimeValuation (nonzero value)

variable {Γ : List (Fm PTm 1)} (u : GaussianWitness) (q : Request) (e : PTm 1) {p : PTm 1}

def phaseRank :=
  let s := q.movingInputs
  (u.phaseOrbit q).selectedRank s (movingOrder q.tailOrder) (fieldDiscriminant s)

def phaseDivisor :=
  let w := u.phaseOrbit q
  outsideDivisor q (u.phaseRank q) w.frame.trace.columns e w.M

def phaseQuotient := divide (u.phasePower q e) (natCode (u.phaseDivisor q e))

theorem phase_quotient_orders
    (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) q.N)
    (guard : Γ ⊢[PRAAx] q.supplyGuard q.tailOrder) (hp : Γ ⊢[PRAAx] prime p) :
    let s := q.movingInputs
    let w := u.phaseOrbit q
    let r := u.phaseRank q
    let v := w.frame.trace.columns
    let X := w.selectedW s (movingOrder q.tailOrder) (fieldDiscriminant s)
    Γ ⊢[PRAAx] nonzero (u.phaseQuotient q e) ⋏
      zle (requiredOrder q r v e w.M p + ZT.ofNat e * residual p X w.maps.rows r)
        (value p (u.phaseQuotient q e) + value p (u.phaseMultiplier q e)) := by
  intro s w r v X
  let N := (principalData q q.tailOrder one).far
  have tests := outside_orders q r v e w.M hN guard hp
  have size := outside_size q r v e w.M hN guard
  have rank := ((u.phase_lift_ranks q hN).impI.ofNil.impE guard).andE₂
  have unit := (u.phase_divisor_one q hN).impI.ofNil.impE guard
  exact integral_divisor_floor (sampleOrders q r v e w.M) X w.maps.rows r e N
    (u.phaseDivisor q e) hp rank unit size.andE₁ tests.andE₁ tests.andE₂

theorem phase_quotient_split
    (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) q.N)
    (guard : Γ ⊢[PRAAx] q.supplyGuard q.tailOrder) (hp : Γ ⊢[PRAAx] prime p) :
    let w := u.phaseOrbit q
    Γ ⊢[PRAAx] localSplit q (u.phaseRank q) w.frame.trace.columns e w.M p
      (u.phaseQuotient q e) (u.phaseMultiplier q e) := by
  intro w
  have order := (u.phase_quotient_orders q e hN guard hp).andE₂
  have pos := (u.phase_orders q e hN guard hp).andE₁
  unfold localSplit
  ipra_zle [phaseRank,w] 𝔞 e * zsl pos + zsl order

#print axioms phase_quotient_orders
#print axioms phase_quotient_split

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.GaussianWitness
