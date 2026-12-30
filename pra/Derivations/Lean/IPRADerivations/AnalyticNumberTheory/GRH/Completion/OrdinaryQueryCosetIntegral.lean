import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalUnitGraphGram
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryCosetTwist
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexUnitDivisor

/-! # The ordinary coset columns have no denominator charge

The cleared source uses an identity level map and precision zero
at the exceptional primes. The resulting measured columns are
integral everywhere. The full scheduled index can therefore be
used to reduce the required local exponent. -/

set_option autoImplicit false
set_option maxHeartbeats 5800000
set_option maxRecDepth 60400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.GaussianWitness

open_ipra

open LeanProofs.IPRA.Analysis
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open Primes (prime)
open RationalGraphColumns (divisor cost_zero_of_unit)
open RationalLocalClearing (clearCost integral_of_cost_zero)
open RationalLocalLattice (rowLatticeVal)
open RationalMatrixAlgebra (integralRect wellFormedRect_matMul)
open RationalMeasuredLattice (lattice_vs_clearing multiplier_at)
open RationalPrimeValuation (value)

variable {Γ : List (Fm PTm 1)} (u : GaussianWitness) (q : Request) {p : PTm 1}

theorem coset_divisor_one
    (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) q.N) :
    [q.supplyGuard q.tailOrder] ⊢[PRAAx]
      divisor (u.measuredColumns q) (u.measuredRows q) (u.measuredRank q) ≐ one := by
  let s := q.movingInputs
  let t := movingOrder q.tailOrder
  let w := (u.cosetProjection q).orbit
  exact w.selected_divisor_one s t (fieldDiscriminant s) rfl rfl
    (q.supply_sources q.tailOrder).andE₁.andE₁ (u.coset_orbit_data q hN)

theorem coset_cost_zero
    (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) q.N)
    (guard : Γ ⊢[PRAAx] q.supplyGuard q.tailOrder) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] clearCost p (u.measuredColumns q) (u.measuredRows q) (u.measuredRank q) ≐ zero :=
  cost_zero_of_unit hp ((u.coset_divisor_one q hN).impI.ofNil.impE guard)

theorem coset_integral
    (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) q.N)
    (guard : Γ ⊢[PRAAx] q.supplyGuard q.tailOrder) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] integralRect p (u.measuredColumns q) (u.measuredRows q) (u.measuredRank q) :=
  integral_of_cost_zero hp (wellFormedRect_matMul _ _ _ _ _) (u.coset_cost_zero q hN guard hp)

theorem coset_lattice_nonnegative
    (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) q.N)
    (guard : Γ ⊢[PRAAx] q.supplyGuard q.tailOrder) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] zle (ZT.ofNat zero)
      (rowLatticeVal p (u.measuredColumns q) (u.measuredRows q) (u.measuredRank q)) := by
  have rank := (u.measured_rank q hN).impI.ofNil.impE guard
  have cost := u.coset_cost_zero q hN guard hp
  ipra_zle zsl (lattice_vs_clearing hp rank) with -natEq cost

theorem coset_reduced_shift (t : ZT 1)
    (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) q.N)
    (guard : Γ ⊢[PRAAx] q.supplyGuard q.tailOrder) (hp : Γ ⊢[PRAAx] prime p) :
    let r := u.measuredRank q
    Γ ⊢[PRAAx] u.shiftFits q p t (t - ZT.ofNat (quo (u.cosetSchedule q p) r)) := by
  intro r
  have dims := (u.coset_lift_ranks q hN).impI.ofNil.impE guard
  have hr : Γ ⊢[PRAAx] le one r := dims.andE₁.andE₂.andE₂.andE₁
  have pay : Γ ⊢[PRAAx] le (r*quo (u.cosetSchedule q p) r) (u.cosetSchedule q p) :=
    Division.mul_quo_le (Common.pos_of_one_le hr)
  have floor := u.coset_lattice_nonnegative q hN guard hp
  unfold shiftFits
  ipra_zle zsl floor + sl pay

theorem coset_multiplier_direct (e : PTm 1)
    (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) q.N)
    (guard : Γ ⊢[PRAAx] q.supplyGuard q.tailOrder) (hp : Γ ⊢[PRAAx] prime p)
    (hi : Γ ⊢[PRAAx] lt p (comparisonLimit q (u.measuredPower q e))) :
    let r := u.measuredRank q
    let c := (u.cosetSource q).clearing q
    let o := requiredOrder q r (u.measuredDimension q) e (u.measuredMesh q) p
    Γ ⊢[PRAAx] zle (value p (u.cosetMultiplier q e))
      (o + ZT.ofNat (two*e*r) * value p c) := by
  intro r c o
  have lower := u.coset_lattice_nonnegative q hN guard hp
  have eq := multiplier_at (sampleOrders q r (u.measuredDimension q) e (u.measuredMesh q))
    (u.measuredColumns q) (u.measuredRows q) r c e _ hp hi
  unfold RationalMeasuredLattice.content at eq
  ipra_zle [cosetMultiplier,o,requiredOrder,r,c] 𝔞 (two*e) * zsl lower
    with -ZT.toZ_eq eq

#print axioms coset_divisor_one
#print axioms coset_cost_zero
#print axioms coset_integral
#print axioms coset_lattice_nonnegative
#print axioms coset_reduced_shift
#print axioms coset_multiplier_direct

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.GaussianWitness
