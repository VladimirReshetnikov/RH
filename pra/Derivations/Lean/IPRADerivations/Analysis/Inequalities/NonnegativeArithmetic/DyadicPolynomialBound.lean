import IPRADerivations.Foundations.NumeralArithmetic
import IPRADerivations.Analysis.Polynomials.Coefficients.NamedCoefficients.GaussianCoefficientNameBounds

/-! # Closure rules for bounds of the form 2^c V^e -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.DyadicPolynomialBound

open_ipra
open LeanProofs.IPRA.Foundations.NumeralPrimes (num_addition num_le)
open GaussianCoefficientNameBounds (unit)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- A dyadic coefficient and a polynomial degree, both fixed natural
numbers, bound this actual object term. -/
abbrev Fits (Γ : List (Fm PTm n)) (V x : PTm n) (c e : ℕ) :=
  Γ ⊢[PRAAx] le x (unit (num c)*pw V (num e))

theorem base {V x : PTm n} (h : Γ ⊢[PRAAx] le x V) : Fits Γ V x 0 1 :=
  le_congr (.eqRefl _) ((congrMul (pw_zero two) (pw_one V)).eqTrans (one_mul V)).eqSymm h

theorem raise {V x : PTm n} {c d a b : ℕ} (hV : Γ ⊢[PRAAx] le one V)
    (hc : c ≤ d) (he : a ≤ b) (h : Fits Γ V x c a) : Fits Γ V x d b :=
  le_trans h (Common.mul_le_mul (pw_le_pw_exp Common.one_le_two (num_le hc))
    (pw_le_pw_exp hV (num_le he)))

theorem product {V x y : PTm n} {c d a b : ℕ} (h : Fits Γ V x c a) (k : Fits Γ V y d b) :
    Fits Γ V (x*y) (c+d) (a+b) := by
  have u : Γ ⊢[PRAAx] unit (num c)*unit (num d) ≐ unit (num (c+d)) :=
    (pw_add two _ _).eqSymm.eqTrans (congrAp2 powF (num_addition c d) (.eqRefl _))
  have v : Γ ⊢[PRAAx] pw V (num a)*pw V (num b) ≐ pw V (num (a+b)) :=
    (pw_add V _ _).eqSymm.eqTrans (congrAp2 powF (num_addition a b) (.eqRefl _))
  exact le_congr (.eqRefl _) ((by ipra_ring : Γ ⊢[PRAAx]
    unit (num c)*pw V (num a)*(unit (num d)*pw V (num b)) ≐
      (unit (num c)*unit (num d))*(pw V (num a)*pw V (num b))).eqTrans (congrMul u v))
    (Common.mul_le_mul h k)

theorem sum {V x y : PTm n} {c d a b : ℕ} (hV : Γ ⊢[PRAAx] le one V)
    (h : Fits Γ V x c a) (k : Fits Γ V y d b) : Fits Γ V (x+y) (max c d+1) (max a b) := by
  let C := num (max c d) (n := n)
  let E := num (max a b) (n := n)
  let T := unit C*pw V E
  have hx := raise hV (Nat.le_max_left c d) (Nat.le_max_left a b) h
  have hy := raise hV (Nat.le_max_right c d) (Nat.le_max_right a b) k
  have joined : Γ ⊢[PRAAx] le (x+y) (T+T) := le_trans (add_le_add_right y hx) (add_le_add_left T hy)
  exact le_congr (.eqRefl _) ((by dsimp only [T]; ipra_ring : Γ ⊢[PRAAx]
    T+T ≐ (unit C*two)*pw V E).eqTrans (congrMul (pw_succ two C).eqSymm (.eqRefl _))) joined

theorem dyadic (V : PTm n) (b : ℕ) : Fits Γ V (unit (num b)) b 0 :=
  le_congr (.eqRefl _) ((congrMul (.eqRefl _) (pw_zero V)).eqTrans (Common.mul_one_right _)).eqSymm (le_refl _)

theorem digit (V : PTm n) (a b : ℕ) (h : a ≤ 2^b) : Fits Γ V (num a) b 0 :=
  le_trans (le_congr (.eqRefl _) (pw_numeral 2 b).eqSymm (num_le h)) (dyadic V b)

theorem power {V x : PTm n} {c e : ℕ} (k : ℕ) (hx : Fits Γ V x c e) :
    Fits Γ V (pw x (num k)) (c*k) (e*k) := by
  induction k with
  | zero =>
    exact le_congr (pw_zero x).eqSymm ((congrMul (pw_zero two) (pw_zero V)).eqTrans (one_mul one)).eqSymm (le_refl _)
  | succ k ih => exact le_congr (pw_succ x _).eqSymm (.eqRefl _) (product ih hx)

#print axioms raise
#print axioms product
#print axioms sum
#print axioms digit
#print axioms power

end LeanProofs.IPRA.Analysis.DyadicPolynomialBound
