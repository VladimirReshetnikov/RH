import IPRADerivations.Algebra.FiniteSeries.ResidueError
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.VectorDivisibility
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Factorization.PrimePowerGcdProduct

/-! # Extract a prescribed factor from an error at prime-power precision

From t A = t B modulo q = p^k and c t < q, recover the difference
as c times a computed vector. Neither scalar has to divide q. -/

set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients CoordinateCoefficients
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic
open LeanProofs.IPRA.AnalyticNumberTheory.PrimePowerCancellation (gcd_product_reserve)
open LeanProofs.IPRA.Foundations.ChineseRemainder (gcd_pos)

variable [Coefficients] [ModularCoefficients] [CoordinateCoefficients]
  {n : ℕ} {Γ : List (Fm PTm n)}

theorem scaled_residue_error (p k F c t A B : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hc : Γ ⊢[PRAAx] le one c) (ht : Γ ⊢[PRAAx] le one t)
    (small : Γ ⊢[PRAAx] lt (c*t) (pw p k))
    (ha : Γ ⊢[PRAAx] coeffScale (pw p k) F one A ≐ A)
    (hb : Γ ⊢[PRAAx] coeffScale (pw p k) F one B ≐ B)
    (eq : Γ ⊢[PRAAx] coeffScale (pw p k) F t A ≐ coeffScale (pw p k) F t B) :
    let q := pw p k
    Γ ⊢[PRAAx] A ≐ coeffAdd q F B (coeffScale q F c (residueError q F c A B)) := by
  intro q
  let Z := coeffZero q F
  let X := coeffAdd q F A (coeffScale q F (pred q) B)
  have pos := pw_one_le (le_trans Common.one_le_two hp.andE₁) k
  have fixed : Γ ⊢[PRAAx] coeffScale q F one X ≐ X :=
    (scalar_sum_vec _ _ _ _ _ pos).eqTrans (sum_congr _ _ ha
      ((scale_interchange _ _ _ _ _ pos).eqTrans (scalar_right_congr _ _ _ hb)))
  have z : Γ ⊢[PRAAx] coeffScale q F t Z ≐ coeffScale q F t X :=
    (scalar_zero_vec _ _ _).eqTrans (scale_difference_zero A B pos eq).eqSymm
  have base : Γ ⊢[PRAAx] coeffScale q F c Z ≐ Z := scalar_zero_vec _ _ _
  have solved : Γ ⊢[PRAAx] coeffScale q F c (residueError q F c A B) ≐ X := by
    rw [coordinate_scale] at base fixed ⊢
    rw [coordinate_scale,coordinate_scale] at z
    have hg := Common.one_le_of_pos (gcd_pos (B := q) (Common.pos_of_one_le ht))
    exact vector_sufficient q F c X pos hc fixed
      (vector_divisible_of_scaled pos hc hg (le_refl _) (gcd_product_reserve _ _ _ _ hp hc ht small)
        (packet_scale_gcd pos ht z) (vector_necessary_all (le_refl _) base))
  exact ((add_comm_vec _ _ _ _).eqTrans (coeff_add_of_sub _ _ _ _ _ pos hb ha solved)).eqSymm

#print axioms scaled_residue_error

end LeanProofs.IPRA.Algebra.FiniteSeries
