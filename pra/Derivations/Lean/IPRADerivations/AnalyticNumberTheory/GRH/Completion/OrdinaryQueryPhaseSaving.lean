import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMultiplierSaving
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryPhaseRanks
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryRankSaving

/-! # The phase multiplier compared with the rank-one sample

The actual phase rank fits inside the dimension used for the deductions.
The unit graph divisor removes any denominator charge on its columns.
Thus even after reserving the index and dimension savings, the local
multiplier order fits inside the repeated rank-one order. -/

set_option autoImplicit false
set_option maxHeartbeats 5800000
set_option maxRecDepth 63400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.GaussianWitness

open_ipra


open LeanProofs.IPRA.Analysis
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open Primes (prime)
open RationalMeasuredLattice (unit_multiplier_le multiplier_le_power)
open RationalPrimeValuation (value)
open RationalScalarPowerGaussianEmbedding renaming power → scalarPower

variable {Γ : List (Fm PTm 1)} (u : GaussianWitness) (q : Request) (e : PTm 1) {p : PTm 1}

theorem phase_multiplier_saving
    (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) q.N)
    (guard : Γ ⊢[PRAAx] q.supplyGuard q.tailOrder) (hp : Γ ⊢[PRAAx] prime p)
    (hi : Γ ⊢[PRAAx] lt p (principalData q q.tailOrder one).far) :
    let s := q.movingInputs
    let t := movingOrder q.tailOrder
    let D := fieldDiscriminant s
    let w := u.phaseOrbit q
    let r := w.selectedRank s t D
    let v := w.frame.trace.columns
    Γ ⊢[PRAAx] zle (value p (u.phaseMultiplier q e) + ZT.ofNat (sampleSaving q r v e w.M p))
      (ZT.ofNat r * requiredOrder q one one e w.M p) := by
  intro s t D w r v
  have dims := (u.phase_lift_ranks q hN).impI.ofNil.impE guard
  have rv : Γ ⊢[PRAAx] le r v := dims.andE₁.andE₂.andE₂.andE₂.andE₁
  have upper : Γ ⊢[PRAAx] zle (value p (u.phaseMultiplier q e)) (requiredOrder q r v e w.M p) :=
    unit_multiplier_le (sampleOrders q r v e w.M) e _ hp hi dims.andE₂
      ((u.phase_divisor_one q hN).impI.ofNil.impE guard)
  ipra_zle zsl upper + zsl (required_order_saving q r v e w.M p rv)

theorem phase_multiplier_le_sample
    (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) q.N)
    (guard : Γ ⊢[PRAAx] q.supplyGuard q.tailOrder) (hp : Γ ⊢[PRAAx] prime p) :
    let s := q.movingInputs
    let t := movingOrder q.tailOrder
    let D := fieldDiscriminant s
    let w := u.phaseOrbit q
    let r := w.selectedRank s t D
    let N := (principalData q q.tailOrder one).far
    Γ ⊢[PRAAx] zle (value p (u.phaseMultiplier q e))
      (value p (scalarPower (sampleProduct q one one e w.M N) r)) := by
  intro s t D w r N
  let v := w.frame.trace.columns
  refine multiplier_le_power (X := w.selectedW s t D) (L := w.maps.rows) (r := r)
    (sampleOrders q r v e w.M) e N (sampleOrders q one one e w.M) r hp ?_
  ipra_enter [hi] with [guard,hp]
  have paid := u.phase_multiplier_saving q e hN guard hp hi
  ipra_zle [phaseMultiplier,requiredOrder,r,v,w,s,t,D,N] zsl paid + 𝔞 (sampleSaving q r v e w.M p)

#print axioms phase_multiplier_saving
#print axioms phase_multiplier_le_sample

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.GaussianWitness
