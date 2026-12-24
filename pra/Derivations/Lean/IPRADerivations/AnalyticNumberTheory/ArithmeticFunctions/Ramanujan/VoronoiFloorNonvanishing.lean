import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.VoronoiFloorAction
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.VoronoiUnitObstruction

/-! # Nonvanishing for the difference of floors at a large prime

At the first prime power that fails to divide X, the integral row of
signed floor differences cannot be divisible by that power either. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 13000

namespace LeanProofs.IPRA.AnalyticNumberTheory.Voronoi

open_ipra
open LeanProofs.IPRA.DiophantineNumberTheory.SignedDivisibility (not_dvd_of_scaled)
open LeanProofs.IPRA.IntOrder (zabs)
open NewtonUnitMatrix (twistFactor)
open Primes (prime)
open ValuationCongruence (cutoff cutoff_positive)

variable {n : ℕ} {Γ : List (Fm PTm n)} {N e p : PTm n}

theorem floor_nonzero (large : Γ ⊢[PRAAx] le (num 6) N) (he : Γ ⊢[PRAAx] le one e)
    (hp : Γ ⊢[PRAAx] prime p) (big : Γ ⊢[PRAAx] lt (N+e+num 3) p) :
    let c := primitiveMultiplier N p
    let m := cutoff p (twistFactor N e)
    Γ ⊢[PRAAx] neg (dvd m (zabs (translate diffRows N e one (unitData N m c e p)))) := by
  intro c m
  have hn : Γ ⊢[PRAAx] le one N := le_trans (by ipra_le 5) large
  have div : Γ ⊢[PRAAx] dvd p m :=
    dvd_of_multiple ((pw_succ p (Valuation.val p (twistFactor N e))).eqTrans (mul_comm _ _))
  refine not_dvd_of_scaled (K := one) (r := translate errorRows N e one (unitData N m c e p))
    (cutoff_positive _ _ hp.andE₁) ?_ (paired_nonzero large he hp big)
  ipra_zlc [m,c] translate_difference c e one hn div

#print axioms floor_nonzero

end LeanProofs.IPRA.AnalyticNumberTheory.Voronoi
