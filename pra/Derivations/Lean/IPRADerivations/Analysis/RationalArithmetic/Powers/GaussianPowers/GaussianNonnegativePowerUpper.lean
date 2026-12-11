import IPRADerivations.Analysis.RationalArithmetic.Powers.GaussianPowers.GaussianNonnegativePowerDistance
import IPRADerivations.Analysis.RationalArithmetic.Representations.RationalRepresentedUpper
import IPRADerivations.Core.LogicTactics
import IPRADerivations.Foundations.PowerTactics

/-! Reflect a one-sided rational observation allowance through a positive integer power. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianNonnegativePowerUpper

open_ipra
open GaussianDominantPairAlgebra (radiusPoint radiusNumerator radius_represents radius_power)
open GaussianRationalReciprocal (power)
open RationalValueBounds (upper)
open RationalRepresentedUpper (left right to_signed from_signed)
open PolynomialBisection (slack)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem root_gap (x y z k : PTm n) (hk : Γ ⊢[PRAAx] le one k)
    (h : Γ ⊢[PRAAx] le (pw x k) (pw y k+pw z k)) : Γ ⊢[PRAAx] le x (y+z) := by
  ipra_rcases lt_or_le y x as large | small with [hk, h]
  · have order := le_of_lt large
    have gap := GaussianNonnegativePowerDistance.natural_gap_le x y k order hk
    have small := Order.monus_le_of_le_add h
    have root := RationalNonnegativePowerOrder.natural_power_order_reflect _ _ k hk (le_trans gap small)
    exact le_congr ((add_comm _ _).eqTrans (eq_add_of_le order).eqSymm) (add_comm _ _) (add_le_add_right y root)
  · exact le_trans small (le_add_right y z)

/-- The real coordinate of the normalized rational point represents a/b. -/
theorem radius_real_represents (a b : PTm n) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] RationalArithmetic.represents (fstT (radiusPoint a b)) (ZT.ofNat a) b :=
  GaussianRationalHorner.scalar_congr (.eqRefl _) (by
    apply ZT.derive
    simp only [radiusNumerator, ComplexLogarithmRemainder.eval_re_code]) (.eqRefl _)
    (radius_represents a b hb).andE₁

/-- Clear a one-sided error bound between nonnegative rational representations. -/
theorem natural_upper (x y a b c d A B : PTm n)
    (hx : Γ ⊢[PRAAx] RationalArithmetic.represents x (ZT.ofNat a) b)
    (hy : Γ ⊢[PRAAx] RationalArithmetic.represents y (ZT.ofNat c) d)
    (h : Γ ⊢[PRAAx] upper x y A B) :
    Γ ⊢[PRAAx] le (a*d*B) (c*b*B+A*b*d) := by
  have s := to_signed x y (ZT.ofNat a) (ZT.ofNat c) b d A B hx hy h
  have eq := zle_toZ s
  apply le_of_eq_add (d := slack (left (ZT.ofNat a) d B) (right (ZT.ofNat c) b d A B))
  apply deriveNat
  simp only [left, right, ZT.toZ_ofNat, ZT.toZ_add, ZT.toZ_mul] at eq
  ipra_simps
  dsimp only [slack, left, right]
  linear_combination -eq

private theorem upper_of_natural (x y a b c d A B : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (hd : Γ ⊢[PRAAx] le one d)
    (hx : Γ ⊢[PRAAx] RationalArithmetic.represents x (ZT.ofNat a) b)
    (hy : Γ ⊢[PRAAx] RationalArithmetic.represents y (ZT.ofNat c) d)
    (h : Γ ⊢[PRAAx] le (a*d*B) (c*b*B+A*b*d)) :
    Γ ⊢[PRAAx] upper x y A B := by
  apply from_signed x y (ZT.ofNat a) (ZT.ofNat c) b d A B hb hd hx hy
  apply zle_of_toZ (monus (c*b*B+A*b*d) (a*d*B))
  have eq := natEq (eq_add_of_le h)
  simp only [left, right, ZT.toZ_ofNat, ZT.toZ_add, ZT.toZ_mul]
  ipra_simps
  linear_combination -eq

/-- An upper error of (A/B)^k between powers of nonnegative rational values
gives the upper error A/B between the original values. -/
theorem radius_power_upper (a b c d k A B : PTm n) (hb : Γ ⊢[PRAAx] le one b)
    (hd : Γ ⊢[PRAAx] le one d) (hk : Γ ⊢[PRAAx] le one k)
    (h : Γ ⊢[PRAAx] upper (fstT (power (radiusPoint a b) k)) (fstT (power (radiusPoint c d) k))
      (pw A k) (pw B k)) :
    Γ ⊢[PRAAx] upper (fstT (radiusPoint a b)) (fstT (radiusPoint c d)) A B := by
  have u := radius_real_represents (pw a k) (pw b k) (pw_one_le hb k)
  have v := radius_real_represents (pw c k) (pw d k) (pw_one_le hd k)
  have powered := RationalValueBounds.upper_congr
    (congrFst (radius_power a b k hb)) (congrFst (radius_power c d k hd)) (.eqRefl _) (.eqRefl _) h
  have clear := natural_upper _ _ _ _ _ _ _ _ u v powered
  have root := root_gap (a*d*B) (c*b*B) (A*b*d) k hk (le_congr (by ipra_pow_eq) (by ipra_pow_eq) clear)
  exact upper_of_natural _ _ a b c d A B hb hd (radius_real_represents a b hb) (radius_real_represents c d hd) root

#print axioms radius_power_upper

end LeanProofs.IPRA.Analysis.GaussianNonnegativePowerUpper
