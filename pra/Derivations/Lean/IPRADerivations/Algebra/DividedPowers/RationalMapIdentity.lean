import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # Differential certificates for a rational map of the translated cubic

With v = 2y + ax, a motion of speed one satisfies x′ = v and v′ = K(a,x).
The proposed image at speed μ is given by BX = A and B²V = Cv.
Two identities in the single variable x certify the derivatives of these
formulas. Clearing B before differentiating the errors avoids any need
to invert B, μ or an integer in the coefficient ring. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Algebra.DividedPowers.RationalMap

variable {R : Type*} [CommRing R]

def H (a x : R) := 4 * x + 4 * x ^ 3 + a ^ 2 * x ^ 2

def K (a x : R) := 2 + 6 * x ^ 2 + a ^ 2 * x

theorem velocity_sq (a x y : R) (h : y ^ 2 + a * x * y = x + x ^ 3) :
    (2 * y + a * x) ^ 2 = H a x := by
  unfold H
  linear_combination 4 * h

theorem velocity_derivative (a x y u : R) :
    2 * (u * (1 + 3 * x ^ 2 - a * y)) + a * (u * (2 * y + a * x)) = u * K a x := by
  unfold K
  ring

/-! Ax, Bx and Cx are the polynomial derivatives evaluated at x.
Multiplication by v converts them to derivatives along the motion. -/

theorem certificate_X (v μ A B C Ax Bx : R)
    (h : B * Ax - A * Bx = μ * C) :
    B * (Ax * v) - A * (Bx * v) = μ * C * v := by
  rw [← h, sub_mul, mul_assoc, mul_assoc]

theorem certificate_V (a x v μ A B C Bx Cx : R)
    (h : (B * Cx - 2 * C * Bx) * H a x + C * B * K a x =
      μ * B * (2 * B ^ 2 + 6 * A ^ 2 + a ^ 2 * A * B))
    (curve : v ^ 2 = H a x) :
    (B * (Cx * v) - 2 * C * (Bx * v)) * v + C * B * K a x =
      μ * B * (2 * B ^ 2 + 6 * A ^ 2 + a ^ 2 * A * B) := by
  rw [← curve] at h
  linear_combination h

/-! Here dA, dB and dC are already derivatives along the motion.
In an induction on derivative tables the two image equations hold
at the preceding precision. -/

theorem error_X (v X V μ A B C dA dB : R)
    (cert : B * dA - A * dB = μ * C * v)
    (hx : B * X = A) (hv : B ^ 2 * V = C * v) :
    B * (dB * X + B * (μ * V) - dA) = 0 := by
  linear_combination dB * hx + μ * hv - cert

theorem error_V (a x v X V μ A B C dB dC : R)
    (cert : (B * dC - 2 * C * dB) * v + C * B * K a x =
      μ * B * (2 * B ^ 2 + 6 * A ^ 2 + a ^ 2 * A * B))
    (hx : B * X = A) (hv : B ^ 2 * V = C * v) :
    B * (2 * B * dB * V + B ^ 2 * (μ * K a X) - (dC * v + C * K a x)) = 0 := by
  rw [← hx] at cert
  unfold K at cert ⊢
  linear_combination 2 * dB * hv - cert

#print axioms velocity_sq
#print axioms velocity_derivative
#print axioms certificate_X
#print axioms certificate_V
#print axioms error_X
#print axioms error_V

end LeanProofs.IPRA.Algebra.DividedPowers.RationalMap
