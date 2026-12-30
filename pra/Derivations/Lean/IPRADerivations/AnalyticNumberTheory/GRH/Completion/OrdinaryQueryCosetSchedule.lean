import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryCosetOrders
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQuerySelectedGraph

/-! # Scheduled prime costs for the ordinary coset multiplier

The signed order retains the positive Smith factors as well as
the denominator costs. The graph schedule bounds the latter for
the actual selected matrix at an arbitrary prime. -/

set_option autoImplicit false
set_option maxHeartbeats 5350000
set_option maxRecDepth 56000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra


open LeanProofs.IPRA.Analysis
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open Primes (prime)
open RationalGraphColumns (divisor_val)
open RationalLocalLattice (rowLatticeVal)
open RationalMeasuredLattice (lattice_vs_clearing multiplier_at)
open RationalPrimeValuation (value)
open TerminalIndexEffective (request)

variable {Γ : List (Fm PTm 1)} (u : GaussianWitness) (q : Request) (e : PTm 1) {p : PTm 1}

def GaussianWitness.cosetSchedule (p : PTm 1) :=
  let s := q.movingInputs
  let t := movingOrder q.tailOrder
  let w := (u.cosetProjection q).orbit
  let τ := w.scheduledSteps s t (fieldDiscriminant s)
  request (principalData q q.tailOrder w.M) one τ w.maps.width p (var 0)

theorem GaussianWitness.coset_lattice_floor
    (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) q.N)
    (guard : Γ ⊢[PRAAx] q.supplyGuard q.tailOrder) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] zle (-ZT.ofNat (u.cosetSchedule q p))
      (rowLatticeVal p (u.measuredColumns q) (u.measuredRows q) (u.measuredRank q)) := by
  let w := (u.cosetProjection q).orbit
  have orbit := (Prf.impI (u.coset_orbit_data q hN)).ofNil.impE guard
  have graph := (((Prf.impI (selected_graph_of_supply q w p hN)).ofNil.impE guard).impE orbit).impE hp
  have fee := le_congr (divisor_val (u.measuredColumns q) (u.measuredRows q)
    (u.measuredRank q) hp) (.eqRefl (u.cosetSchedule q p)) graph
  have rank := (Prf.impI (u.measured_rank q hN)).ofNil.impE guard
  have lower := lattice_vs_clearing hp rank
  ipra_zle sl fee + zsl lower

theorem GaussianWitness.coset_multiplier_ceiling
    (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) q.N)
    (guard : Γ ⊢[PRAAx] q.supplyGuard q.tailOrder) (hp : Γ ⊢[PRAAx] prime p)
    (hi : Γ ⊢[PRAAx] lt p (comparisonLimit q (u.measuredPower q e))) :
    let r := u.measuredRank q
    let c := (u.cosetSource q).clearing q
    let o := requiredOrder q r (u.measuredDimension q) e (u.measuredMesh q) p
    Γ ⊢[PRAAx] zle (value p (u.cosetMultiplier q e))
      (o + ZT.ofNat (two*e) * (ZT.ofNat (u.cosetSchedule q p) + ZT.ofNat r * value p c)) := by
  intro r c o
  have lower := u.coset_lattice_floor q hN guard hp
  have eq := multiplier_at (sampleOrders q r (u.measuredDimension q) e (u.measuredMesh q))
    (u.measuredColumns q) (u.measuredRows q) r c e _ hp hi
  unfold RationalMeasuredLattice.content at eq
  ipra_zle [GaussianWitness.cosetMultiplier,o,requiredOrder,r,c] 𝔞 (two*e) * zsl lower
    with -ZT.toZ_eq eq

#print axioms GaussianWitness.coset_lattice_floor
#print axioms GaussianWitness.coset_multiplier_ceiling

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
