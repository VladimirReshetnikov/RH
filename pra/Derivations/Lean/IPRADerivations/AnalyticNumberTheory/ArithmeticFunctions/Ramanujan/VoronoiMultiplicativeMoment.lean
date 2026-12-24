import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.VoronoiNormalizedMoments
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.SignedUnitMomentDivisibility

/-! # Nonvanishing of the original multiplicative floor moment

For integral multiplicative arrays of the indicated parity the value
at the inverse scales the moment under a unit translation. Consequently
the original floor moment itself survives at the valuation cutoff. -/

set_option autoImplicit false
set_option maxHeartbeats 760000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.AnalyticNumberTheory.Voronoi

open_ipra
open LeanProofs.IPRA.Combinatorics.BinomialLinear (sign)
open LeanProofs.IPRA.IntOrder (zabs)
open SignedUnitPermutation (supported multiplicative not_dvd_dot_of_moment)
open NewtonUnitMatrix (twistFactor)
open Primes (prime)
open ValuationCongruence (cutoff)

variable {n : ℕ} {Γ : List (Fm PTm n)} {N e p : PTm n}

theorem multiplicative_moment (y : ZB) (z : PTm n) (support : Γ ⊢[PRAAx] supported y N z)
    (mult : Γ ⊢[PRAAx] multiplicative y N z)
    (norm : Γ ⊢[PRAAx] ZT.eq (y.val one z) (ZT.ofNat one))
    (parity : Γ ⊢[PRAAx] ZT.eq (y.val (monus N one) z) (-(sign e)))
    (large : Γ ⊢[PRAAx] le (num 6) N) (he : Γ ⊢[PRAAx] le one e)
    (hp : Γ ⊢[PRAAx] prime p) (big : Γ ⊢[PRAAx] lt (N+e+num 3) p) :
    let c := primitiveMultiplier N p
    let m := cutoff p (twistFactor N e)
    Γ ⊢[PRAAx] neg (dvd m (zabs (ZB.dot diffRows y N (unitData N m c e p) z))) := by
  intro c m
  exact not_dvd_dot_of_moment diffRows y (unitData N m c e p) z
    (le_trans (by ipra_le 4) large) mult (normalized_moment y z support norm parity large he hp big)

#print axioms multiplicative_moment

end LeanProofs.IPRA.AnalyticNumberTheory.Voronoi
