import IPRADerivations.Algebra.DividedPowers.KummerRelation

/-! # Homogeneous forms of the Kummer addition relation

With input coordinates v/b and u/c the leading and trailing
coefficients are squares. For equal inputs the middle coefficient
gives the numerator of the doubled coordinate. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Algebra.DividedPowers.RationalMap.Kummer

variable {R : Type*} [CommRing R]

def leading (b v c u : R) := b*c - v*u

def trailing (b v c u : R) := v*c - u*b

def center (a b v c u : R) := 2 * (v*c + u*b) * (b*c + v*u) + a^2*(v*c)*(u*b)

def numerator (a b v c u x : R) := center a b v c u - x * leading b v c u ^ 2

theorem leading_clear (b f c g : R) :
    leading b (f*b) c (g*c) = (1-f*g)*(b*c) := by unfold leading; ring

theorem trailing_clear (b f c g : R) :
    trailing b (f*b) c (g*c) = (f-g)*(b*c) := by unfold trailing; ring

theorem center_clear (a b f c g : R) :
    center a b (f*b) c (g*c) = middle a f g * (b*c)^2 := by
  unfold center middle
  ring

theorem relation_clear {a b f c g x : R} (rel : relation a f g x = 0) :
    x * numerator a b (f*b) c (g*c) x = trailing b (f*b) c (g*c) ^ 2 := by
  rw [numerator, leading_clear, center_clear, trailing_clear]
  unfold relation at rel
  linear_combination -(b*c)^2 * rel

theorem double_clear {a b f w : R} (eq : (1 - f^2)^2 * w = H a f) :
    numerator a b (f*b) b (f*b) 0 = w * leading b (f*b) b (f*b) ^ 2 := by
  rw [numerator, zero_mul, sub_zero, center_clear, diagonal, leading_clear, ← eq, ← sq f]
  ring

theorem odd_clear {b f c g x w : R} (eq : (1-f*g)^2 * w * x = (f-g)^2) :
    trailing b (f*b) c (g*c) ^ 2 = x * (w * leading b (f*b) c (g*c) ^ 2) := by
  rw [trailing_clear, leading_clear, mul_pow, ← eq]
  ring

#print axioms relation_clear
#print axioms double_clear
#print axioms odd_clear

end LeanProofs.IPRA.Algebra.DividedPowers.RationalMap.Kummer
