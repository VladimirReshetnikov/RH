import IPRADerivations.Algebra.DividedPowers.KummerHomogeneous
import IPRADerivations.Algebra.PolynomialTop

/-! # Exact degree and normalization at infinity for the binary steps

At degree n² the pair of top coefficients is (1,0) for even n
and (0,1) for odd n, with the denominator written first. The product
identity at the odd step accounts for the drop by one degree. -/

set_option autoImplicit false
set_option maxHeartbeats 1450000

namespace LeanProofs.IPRA.Algebra.DividedPowers.RationalMap.Kummer

open Polynomial

variable {R : Type*} [CommRing R] {B V D U W : R[X]} {r s : ℕ} {b v d u : R}

theorem leading_top (hb : PolynomialTop B r b) (hv : PolynomialTop V r v)
    (hd : PolynomialTop D s d) (hu : PolynomialTop U s u) :
    PolynomialTop (leading B V D U) (r+s) (leading b v d u) :=
  (hb.mul hd).sub (hv.mul hu)

theorem trailing_top (hb : PolynomialTop B r b) (hv : PolynomialTop V r v)
    (hd : PolynomialTop D s d) (hu : PolynomialTop U s u) :
    PolynomialTop (trailing B V D U) (r+s) (trailing b v d u) :=
  (hv.mul hd).sub ((hu.mul hb).reindex (Nat.add_comm s r))

theorem center_top (a : R) (hb : PolynomialTop B r b) (hv : PolynomialTop V r v)
    (hd : PolynomialTop D s d) (hu : PolynomialTop U s u) :
    PolynomialTop (center (C a) B V D U) (2*(r+s)) (center a b v d u) := by
  have t := hv.mul hd
  have w := (hu.mul hb).reindex (Nat.add_comm s r)
  have left := ((PolynomialTop.constant (2 : R)).mul (t.add w)).mul ((hb.mul hd).add (hv.mul hu))
  have right := ((PolynomialTop.constant (a^2)).mul t).mul w
  simpa only [center, map_ofNat, map_pow, Nat.zero_add, two_mul] using left.add right

structure Degree (n : ℕ) (B V : R[X]) : Prop where
  den : PolynomialTop B (n^2) (if n%2 = 0 then 1 else 0)
  num : PolynomialTop V (n^2) (if n%2 = 0 then 0 else 1)

theorem Degree.double (h : Degree r B V) (a : R) :
    Degree (2*r) (leading B V B V ^ 2) (numerator (C a) B V B V 0) := by
  have eq : 2*(r^2+r^2) = (2*r)^2 := by ring
  have l := ((leading_top h.den h.num h.den h.num).square).reindex eq
  have c := (center_top a h.den h.num h.den h.num).reindex eq
  constructor
  · split at l <;> simpa [leading] using l
  · split at c <;> simpa [numerator, center] using c

theorem Degree.adjacent (h : Degree r B V) (k : Degree (r+1) D U)
    (prod : X * W = trailing B V D U ^ 2) :
    Degree (2*r+1) (leading B V D U ^ 2) W := by
  have eq : 2*(r^2+(r+1)^2) = (2*r+1)^2+1 := by ring
  have l := (leading_top h.den h.num k.den k.num).reindex
    (show r^2+(r+1)^2 = 2*r*(r+1)+1 by ring)
  have t := (trailing_top h.den h.num k.den k.num).square.reindex eq
  have low : PolynomialTop (leading B V D U) (2*r*(r+1)+1) 0 := by
    by_cases even : r%2 = 0
    · simpa [leading, even, show (r+1)%2 ≠ 0 by omega] using l
    · simpa [leading, even, show (r+1)%2 = 0 by omega] using l
  have top : PolynomialTop (X * W) ((2*r+1)^2+1) 1 := by
    rw [prod]
    by_cases even : r%2 = 0
    · simpa [trailing, even, show (r+1)%2 ≠ 0 by omega] using t
    · simpa [trailing, even, show (r+1)%2 = 0 by omega] using t
  constructor
  · rw [if_neg (by omega : (2*r+1)%2 ≠ 0)]
    apply PolynomialTop.low
    have deg := natDegree_mul_le_of_le low.lower low.lower
    rw [_root_.sq (leading B V D U), show (2*r+1)^2 = 2*r*(r+1)+2*r*(r+1)+1 by ring]
    exact Nat.lt_succ_of_le deg
  · rw [if_neg (by omega : (2*r+1)%2 ≠ 0)]
    refine ⟨natDegree_le_iff_coeff_eq_zero.mpr (fun i hi => ?_), ?_⟩
    · rw [← coeff_X_mul]
      exact coeff_eq_zero_of_natDegree_lt (top.bound.trans_lt (Nat.succ_lt_succ hi))
    · rw [← coeff_X_mul]
      exact top.coeff

#print axioms Degree.double
#print axioms Degree.adjacent

end LeanProofs.IPRA.Algebra.DividedPowers.RationalMap.Kummer
