import IPRADerivations.Algebra.FiniteSeries.QuadraticSeeds
import IPRADerivations.Algebra.FiniteSeries.OrbitSeed

/-! # A full orbit from an internal quadratic element

A normalized square root of −c in the coefficient algebra supplies
a separated root of order p²−1 when −c is nonsquare modulo p.
The bounded field search also supplies the averaging denominator. -/

set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Algebra.PolynomialWords (noRoot)

variable [Coefficients] [ModularCoefficients] [CoordinateCoefficients]
  {n : ℕ} {Γ : List (Fm PTm n)}

theorem quadratic_orbit (p k F R S c B m : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le one k)
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (h : Γ ⊢[PRAAx] noRoot p c) (size : Γ ⊢[PRAAx] succ m ≐ p*p)
    (hb : let q := pw p k
          Γ ⊢[PRAAx] coeffMul q F R S (coeffUnit q F R S) B ≐ B)
    (sq : let q := pw p k
          Γ ⊢[PRAAx] coeffMul q F R S B B ≐ coeffScale q F (pred q) (coeffScalar q F R S c)) :
    ∃ Z : PTm n, Γ ⊢[PRAAx] orbitSeed p k F R S Z m := by
  have seeds := (quadratic_seeds hp hk hF hR h hb sq).andE₂.andE₂
  have order := seeds.andE₂.andE₂
  exact ⟨_, square_orbit_seed p k F R S _ _ _ m hp hk hF hR size seeds.andE₁ order.andE₁ order.andE₂⟩

#print axioms quadratic_orbit

end LeanProofs.IPRA.Algebra.FiniteSeries
