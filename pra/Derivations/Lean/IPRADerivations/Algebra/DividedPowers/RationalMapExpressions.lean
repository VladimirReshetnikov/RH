import IPRADerivations.Algebra.SeriesExpr
import IPRADerivations.Algebra.DividedPowers.RationalMapIdentity

/-! # Series expressions for a rational map and its differential

The inputs A, B and C denote the polynomial values along the source
motion. The error expressions use only their values and the three
coordinates v, X and V. In particular the degree of the rational map
does not affect the size of either expression. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Algebra.DividedPowers.RationalMap

open SeriesExpr

variable {T R : Type} [CommRing R]

def xError (A B X : T) : SeriesExpr T :=
  atom B * atom X - atom A

def vError (B C v V : T) : SeriesExpr T :=
  atom B * atom B * atom V - atom C * atom v

theorem value_xError (f : T → R) (A B X : T) :
    value f (xError A B X) = f B * f X - f A := by
  rw [sub_eq_add_neg]
  rfl

theorem value_vError (f : T → R) (B C v V : T) :
    value f (vError B C v V) = f B ^ 2 * f V - f C * f v := by
  rw [sub_eq_add_neg, pow_two]
  rfl

theorem initial_xError (f : T → R) (A B X : T) (hA : f A = 0) (hX : f X = 0) :
    value f (xError A B X) = 0 := by
  rw [value_xError, hA, hX, mul_zero, sub_self]

theorem initial_vError (f : T → R) (B C v V : T) (hv : f v = 0) (hV : f V = 0) :
    value f (vError B C v V) = 0 := by
  rw [value_vError, hv, hV, mul_zero, mul_zero, sub_self]

theorem tangent_xError (f d : T → R) (A B X : T) :
    tangent f d (xError A B X) = d B * f X + f B * d X - d A := by
  rw [sub_eq_add_neg]
  rfl

theorem tangent_vError (f d : T → R) (B C v V : T) :
    tangent f d (vError B C v V) =
      2 * f B * d B * f V + f B ^ 2 * d V - (d C * f v + f C * d v) := by
  have sq : 2 * f B * d B = d B * f B + f B * d B := by
    rw [mul_assoc, two_mul, mul_comm (d B) (f B)]
  rw [sq, sub_eq_add_neg, pow_two]
  rfl

theorem error_tangents (f d : T → R) (a x v X V : T) (μ : R) (A B C : T)
    (certX : f B * d A - f A * d B = μ * f C * f v)
    (certV : (f B * d C - 2 * f C * d B) * f v + f C * f B * K (f a) (f x) =
      μ * f B * (2 * f B ^ 2 + 6 * f A ^ 2 + f a ^ 2 * f A * f B))
    (hv : d v = K (f a) (f x))
    (hX : d X = μ * f V) (hV : d V = μ * K (f a) (f X))
    (ex : value f (xError A B X) = 0) (ev : value f (vError B C v V) = 0) :
    f B * tangent f d (xError A B X) = 0 ∧ f B * tangent f d (vError B C v V) = 0 := by
  rw [value_xError, sub_eq_zero] at ex
  rw [value_vError, sub_eq_zero] at ev
  rw [tangent_xError, tangent_vError, hv, hX, hV]
  exact ⟨error_X _ _ _ _ _ _ _ _ _ certX ex ev, error_V _ _ _ _ _ _ _ _ _ _ _ certV ex ev⟩

#print axioms value_xError
#print axioms value_vError
#print axioms initial_xError
#print axioms initial_vError
#print axioms tangent_xError
#print axioms tangent_vError
#print axioms error_tangents

end LeanProofs.IPRA.Algebra.DividedPowers.RationalMap
