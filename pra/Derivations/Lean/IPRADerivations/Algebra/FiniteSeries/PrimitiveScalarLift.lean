import IPRADerivations.Algebra.FiniteSeries.ScalarSeparation
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.PrimitiveResidue

/-! # A uniform primitive scalar lift

The bounded maximum-order search gives one scalar for each prime.
The same choice works in every coefficient system and at every
positive precision. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.AnalyticNumberTheory
open Primes (prime)
open ModularArithmetic (primitiveSeed primitive_seed)

variable [Coefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem primitive_scalar_lift (p k F R S : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le one k)
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F)) :
    let a := primitiveSeed p
    Γ ⊢[PRAAx] neg (dvd p a) ⋏
      primitiveResidue p k F R S (primeLift p k F R S a) (pred (pw p one)) := by
  have seed := primitive_seed p hp
  exact .andI seed.andE₁ (prime_lift_primitive_residue _ _ _ _ _ _ _ hp hk hF hR seed.andE₂)

#print axioms primitive_scalar_lift

end LeanProofs.IPRA.Algebra.FiniteSeries
