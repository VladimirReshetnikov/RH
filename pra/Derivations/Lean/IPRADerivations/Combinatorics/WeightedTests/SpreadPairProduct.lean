import IPRADerivations.Combinatorics.WeightedTests.SpreadPowerComparison

/-! # Combining two square estimates

A bound on the product of the gains suffices. Squaring the target
lets us use each estimate once, including when a factor is zero. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {X Y W P G H d e t D k : PTm n}

theorem product_le_of_squares (weight : Γ ⊢[PRAAx] le W (X*Y))
    (gain : Γ ⊢[PRAAx] le (d*e*(d*e)) (G*H))
    (hx : Γ ⊢[PRAAx] le (P*G*(X*X)) (t*D))
    (hy : Γ ⊢[PRAAx] le (P*H*(Y*Y)) (t*D)) :
    Γ ⊢[PRAAx] le (P*W*d*e) (t*D) := by
  apply Common.le_of_sq_le
  refine le_trans ?_ (Common.mul_le_mul hx hy)
  exact le_congr (by ipra_ring) (by ipra_ring)
    (mul_le_mul_left (P*P) (Common.mul_le_mul (Common.mul_le_mul weight weight) gain))

theorem product_le_of_power_squares (weight : Γ ⊢[PRAAx] le W (X*Y))
    (gain : Γ ⊢[PRAAx] le (d*e*(d*e)) (G*H))
    (hx : Γ ⊢[PRAAx] le (P*pw G k*(X*X)) (t*D))
    (hy : Γ ⊢[PRAAx] le (P*pw H k*(Y*Y)) (t*D)) :
    Γ ⊢[PRAAx] le (P*W*pw d k*pw e k) (t*D) :=
  product_le_of_squares weight
    (le_congr (by ipra_pow_eq) (pw_mul_bases _ _ _) (pw_le_pw k gain)) hx hy

/-- Retain a common denominator R in the gain comparison. -/
theorem product_le_scaled {R : PTm n} (weight : Γ ⊢[PRAAx] le W (X*Y))
    (gain : Γ ⊢[PRAAx] le (d*e*(d*e)) (R*R*(G*H)))
    (hx : Γ ⊢[PRAAx] le (P*G*(X*X)) (t*D))
    (hy : Γ ⊢[PRAAx] le (P*H*(Y*Y)) (t*D)) :
    Γ ⊢[PRAAx] le (P*W*d*e) (t*(R*D)) :=
  product_le_of_squares (G := R*G) (H := R*H) weight
    (le_congr (.eqRefl _) (by ipra_ring) gain)
    (le_congr (by ipra_ring) (by ipra_ring) (mul_le_mul_left R hx))
    (le_congr (by ipra_ring) (by ipra_ring) (mul_le_mul_left R hy))

#print axioms product_le_scaled
#print axioms product_le_of_squares
#print axioms product_le_of_power_squares

end LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers
