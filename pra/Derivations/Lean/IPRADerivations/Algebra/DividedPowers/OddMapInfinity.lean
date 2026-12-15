import IPRADerivations.Algebra.PolynomialHomogeneousTop
import IPRADerivations.Algebra.DividedPowers.OddMapDifferential

/-! # Leading coefficient of a rational coordinate from the curve equation

Multiplying the Jacobian by X makes its two derivative terms
degree preserving. Their leading multipliers differ by one even in
positive characteristic. Compare the squares after applying the
curve equation to determine the normalization at infinity. -/

set_option autoImplicit false
set_option maxHeartbeats 670000

namespace LeanProofs.IPRA.Algebra.DividedPowers.RationalMap

open Polynomial

variable {R : Type*} [CommRing R] {P V W T D : R[X]} {d : ℕ} {a b c z : R}

theorem jacobian_top (den : PolynomialTop P d a) (num : PolynomialTop V (2*d+1) b) :
    PolynomialTop (X * (derivative V * P - 2 * V * derivative P)) (3*d+1) (a*b) := by
  have left := (num.euler.mul den).reindex (e := 3*d+1) (by omega)
  have right := (((PolynomialTop.constant (2 : R)).mul num).mul den.euler).reindex
    (e := 3*d+1) (by omega)
  have sum := left.sub right
  rw [map_ofNat] at sum
  rw [show X * (derivative V * P - 2 * V * derivative P) =
    X * derivative V * P - 2 * V * (X * derivative P) by ring]
  refine ⟨sum.bound, sum.coeff.trans ?_⟩
  push_cast
  ring

theorem leading_relation (den : PolynomialTop P d a) (num : PolynomialTop V (2*d+1) b)
    (left : PolynomialTop W 3 c) (right : PolynomialTop T (6*d+3) (c*b^3))
    (unit : IsUnit c) (top : IsUnit b)
    (jac : derivative V * P - 2 * V * derivative P = C z * D)
    (curve : W * D^2 = T) : z^2 * b = a^2 := by
  have x : PolynomialTop (X : R[X]) 1 1 := PolynomialTop.variable_top
  have l := (left.mul (jacobian_top den num).square).reindex (e := 6*d+5) (by omega)
  have r := (((PolynomialTop.constant z).square.mul x.square).mul right).reindex
    (e := 6*d+5) (by omega)
  rw [jac, show W * (X * (C z * D))^2 = C z ^ 2 * X^2 * T by rw [← curve]; ring] at l
  have eq := r.coeff.symm.trans l.coeff
  apply (unit.mul (top.pow 2)).mul_right_inj.mp
  linear_combination eq

theorem odd_cubic_top (den : PolynomialTop P d a) (num : PolynomialTop V (2*d+1) b)
    (u : R) : PolynomialTop (oddCubic (C u) V P) (6*d+3) (4*b^3) := by
  have lead := ((PolynomialTop.constant (4 : R)).mul (num.pow 3)).reindex
    (e := 6*d+3) (by omega)
  have middle : PolynomialTop (C u ^ 2 * V ^ 2 * P ^ 2) (6*d+3) 0 :=
    PolynomialTop.low ((((PolynomialTop.constant u).square.mul num.square).mul den.square).bound.trans_lt
      (by omega))
  have last := (((PolynomialTop.constant (4 : R)).mul num).mul (den.pow 4)).bound
  have low : PolynomialTop (C (4 : R) * V * P ^ 4) (6*d+3) 0 :=
    PolynomialTop.low (last.trans_lt (by omega))
  simpa only [oddCubic, map_ofNat, add_zero] using (lead.add middle).add low

#print axioms leading_relation
#print axioms odd_cubic_top

end LeanProofs.IPRA.Algebra.DividedPowers.RationalMap
