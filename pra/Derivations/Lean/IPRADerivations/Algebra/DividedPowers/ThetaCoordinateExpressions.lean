import IPRADerivations.Algebra.DividedPowers.RationalMapIdentity
import IPRADerivations.Algebra.SeriesExpr

/-! # Recovering two cleared coordinate equations from one theta identity

Write D = P(x), B = D². The theta test at zero translation gives
A = r² B X. Its first derivative determines B² V when X′ = r V and
r is invertible. No division by D or by the source velocity is needed. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace LeanProofs.IPRA.Algebra.DividedPowers.ThetaCoordinates

open SeriesExpr RationalMap

variable {T R : Type} [CommRing R]

def numerator (a k e x D D₁ D₂ : R) :=
  (k * x + e) * D ^ 2 - (H a x * (D₂ * D - D₁ ^ 2) + K a x * D₁ * D)

def numeratorX (a k e x D D₁ D₂ D₃ : R) :=
  k * D ^ 2 + (k * x + e) * (2 * D₁ * D) -
    (2 * K a x * (D₂ * D - D₁ ^ 2) + H a x * (D₃ * D - D₂ * D₁) +
      (12 * x + a ^ 2) * D₁ * D + K a x * (D₂ * D + D₁ ^ 2))

def numExpr (a k e x D D₁ D₂ : T) : SeriesExpr T :=
  let two := (1 : SeriesExpr T) + 1
  let four := two + two
  let aa := atom a * atom a
  let xx := atom x * atom x
  let h := four * atom x + four * (xx * atom x) + aa * xx
  let l := two + (four + two) * xx + aa * atom x
  (atom k * atom x + atom e) * (atom D * atom D) -
    (h * (atom D₂ * atom D - atom D₁ * atom D₁) + l * atom D₁ * atom D)

def scaledExpr (r D X : T) : SeriesExpr T :=
  (atom r * atom r) * ((atom D * atom D) * atom X)

private theorem expr_add (u v : SeriesExpr T) : u + v = .sum u v := rfl
private theorem expr_sub (u v : SeriesExpr T) : u - v = .sum u (.neg v) := rfl
private theorem expr_mul (u v : SeriesExpr T) : u * v = .prod u v := rfl
private theorem expr_one : (1 : SeriesExpr T) = .unit := rfl

theorem value_numExpr (f : T → R) (a k e x D D₁ D₂ : T) :
    value f (numExpr a k e x D D₁ D₂) =
      numerator (f a) (f k) (f e) (f x) (f D) (f D₁) (f D₂) := by
  simp only [numExpr, expr_add, expr_sub, expr_mul, expr_one, value, numerator, H, K]
  ring

theorem value_scaledExpr (f : T → R) (r D X : T) :
    value f (scaledExpr r D X) = f r ^ 2 * (f D ^ 2 * f X) := by
  rw [pow_two, pow_two]
  rfl

theorem tangent_numExpr (f d : T → R) (a k e x D D₁ D₂ D₃ : T)
    (ha : d a = 0) (hk : d k = 0) (he : d e = 0)
    (h₀ : d D = f D₁ * d x) (h₁ : d D₁ = f D₂ * d x) (h₂ : d D₂ = f D₃ * d x) :
    tangent f d (numExpr a k e x D D₁ D₂) =
      numeratorX (f a) (f k) (f e) (f x) (f D) (f D₁) (f D₂) (f D₃) * d x := by
  simp only [numExpr, expr_add, expr_sub, expr_mul, expr_one, value, tangent,
    ha, hk, he, h₀, h₁, h₂, numeratorX, H, K]
  ring

theorem tangent_scaledExpr (f d : T → R) (r D X D₁ x : T) (V : R)
    (hr : d r = 0) (hD : d D = f D₁ * d x) (hX : d X = f r * V) :
    tangent f d (scaledExpr r D X) =
      f r ^ 2 * (2 * f D₁ * f D * d x * f X + f D ^ 2 * (f r * V)) := by
  simp only [scaledExpr, expr_mul, value, tangent, hr, hD, hX]
  ring

theorem cleared_coordinates {A Ax B Bx X V v r w : R}
    (hw : w * r = 1) (h : A = r ^ 2 * (B * X))
    (dh : Ax * v = r ^ 2 * (Bx * v * X + B * (r * V))) :
    B * X = w ^ 2 * A ∧ B ^ 2 * V = w ^ 3 * (B * Ax - Bx * A) * v := by
  have hv : (B * Ax - Bx * A) * v = r ^ 3 * (B ^ 2 * V) := by
    linear_combination B * dh - Bx * v * h
  constructor
  · rw [h, ← mul_assoc, ← mul_pow, hw, one_pow, one_mul]
  · rw [mul_assoc, hv, ← mul_assoc, ← mul_pow, hw, one_pow, one_mul]

#print axioms value_numExpr
#print axioms value_scaledExpr
#print axioms tangent_numExpr
#print axioms tangent_scaledExpr
#print axioms cleared_coordinates

end LeanProofs.IPRA.Algebra.DividedPowers.ThetaCoordinates
