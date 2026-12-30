import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalIntegralMultiplier
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryPhaseIntegral
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryScanMultiplier

/-! # Prime orders for the unscaled phase determinant

The multiplier for the measured phase columns uses only the primes
below the far cutoff. At every prime the Gram determinant contributes
its residual order in addition to the requested order. -/

set_option autoImplicit false
set_option maxHeartbeats 5700000
set_option maxRecDepth 64000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.GaussianWitness

open_ipra

open LeanProofs.IPRA.Analysis
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open Primes (prime)
open RationalGaussianEmbedding (scalarOne)
open RationalMeasuredLattice (multiplier integral_residual_floor residual residual_nonnegative)
open RationalPrimeValuation (nonzero value)
open RationalScalarPowerGaussianEmbedding renaming power → scalarPower

variable {Γ : List (Fm PTm 1)} (u : GaussianWitness) (q : Request) (e : PTm 1) {p : PTm 1}

def phaseOrbit :=
  (u.denominatorProjection q (u.phaseTable q) (u.gridDivisor q)).orbit

def phasePower :=
  let s := q.movingInputs
  scalarPower ((u.phaseOrbit q).measuredGram s (movingOrder q.tailOrder) (fieldDiscriminant s)) e

def phaseMultiplier :=
  let s := q.movingInputs
  let t := movingOrder q.tailOrder
  let D := fieldDiscriminant s
  let w := u.phaseOrbit q
  let r := w.selectedRank s t D
  let f := sampleOrders q r w.frame.trace.columns e w.M
  multiplier f (w.selectedW s t D) w.maps.rows r scalarOne e (principalData q q.tailOrder one).far

theorem phase_multiplier_nonzero : Γ ⊢[PRAAx] nonzero (u.phaseMultiplier q e) :=
  RationalMeasuredLattice.multiplier_nonzero _ _ _ _ _ _ _

theorem phase_orders
    (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) q.N)
    (guard : Γ ⊢[PRAAx] q.supplyGuard q.tailOrder) (hp : Γ ⊢[PRAAx] prime p) :
    let s := q.movingInputs
    let t := movingOrder q.tailOrder
    let D := fieldDiscriminant s
    let w := u.phaseOrbit q
    let r := w.selectedRank s t D
    let v := w.frame.trace.columns
    let extra := residual p (w.selectedW s t D) w.maps.rows r
    Γ ⊢[PRAAx] zle (ZT.ofNat zero) extra ⋏
      zle (requiredOrder q r v e w.M p + ZT.ofNat e * extra)
        (value p (u.phasePower q e) + value p (u.phaseMultiplier q e)) := by
  intro s t D w r v extra
  let N := (principalData q q.tailOrder one).far
  let a := u.denominatorProjection q (u.phaseTable q) (u.gridDivisor q)
  have orbit := u.orbit_of_denominator q _ _ hN (u.phase_table_tests q hN)
  have rank := a.measured_full s t D (orbit.impI.ofNil.impE guard)
  have unit := (u.phase_divisor_one q hN).impI.ofNil.impE guard
  refine .andI (residual_nonnegative hp rank)
    (integral_residual_floor (sampleOrders q r v e w.M) _ _ r e N hp rank unit ?_)
  exact .impI (requiredOrder_nonpositive q r v e w.M N hp.wk (le_refl N) Prf.hyp0)

theorem phase_split
    (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) q.N)
    (guard : Γ ⊢[PRAAx] q.supplyGuard q.tailOrder) (hp : Γ ⊢[PRAAx] prime p) :
    let s := q.movingInputs
    let w := u.phaseOrbit q
    let r := w.selectedRank s (movingOrder q.tailOrder) (fieldDiscriminant s)
    Γ ⊢[PRAAx] localSplit q r w.frame.trace.columns e w.M p
      (u.phasePower q e) (u.phaseMultiplier q e) := by
  intro s w r
  have h := u.phase_orders q e hN guard hp
  unfold localSplit
  ipra_zle [s,w,r] 𝔞 e * zsl h.andE₁ + zsl h.andE₂

#print axioms phase_multiplier_nonzero
#print axioms phase_orders
#print axioms phase_split

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.GaussianWitness
