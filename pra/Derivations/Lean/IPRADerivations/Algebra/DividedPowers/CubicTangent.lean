import IPRADerivations.Algebra.DividedPowers.TangentCoordinate
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.LinearCombination

/-! # A degree-three tangent coordinate at discriminant −3

The curve `y² + a·x·y = x³ + x` with `a² = 4k`, `k² = 3`, has invariant
`j = 0` and complex multiplication by the order of discriminant `−3`. Its
endomorphism `√−3` fixes the marked point of order two and is the map

  `x ↦ V(x)/P(x)²`,  `V = −x·(x + k)²`,  `P = 1 + k·x`.

`cubic_tangent` proves that this is a tangent coordinate of degree three
with tangent `−3`, over every commutative ring in which 2 is invertible.
The Jacobian is `−k·(x + k)·(x² + 1)`, and the pullback identity is
`H·J² = −3·(4V³ + a²V²P² + 4VP⁴)` with `H = 4x + 4x³ + a²x²`.

`cubic_of_fourth_root` starts from one number: a fourth root `v` of 48 and
an inverse `j` of 4, with `k = j·v²`. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 6000

namespace LeanProofs.IPRA.Algebra.DividedPowers.RationalMap

open Polynomial

variable {R : Type*} [CommRing R]

def cubicV (k x : R) := -(3 * x + 2 * k * x ^ 2 + x ^ 3)

def cubicP (k x : R) := 1 + k * x

theorem cubic_V_square (k x : R) (hk : k ^ 2 = 3) : cubicV k x = -x * (x + k) ^ 2 := by
  unfold cubicV
  linear_combination x * hk

theorem cubic_coprime (k x u : R) (hk : k ^ 2 = 3) (hu : 2 * u = 1) :
    IsCoprime (cubicP k x) (cubicV k x) := by
  have hx : IsCoprime (cubicP k x) x := by
    refine ⟨1, -k, ?_⟩
    unfold cubicP
    ring
  have hq : IsCoprime (cubicP k x) (x + k) := by
    refine ⟨-u, u * k, ?_⟩
    unfold cubicP
    linear_combination u * hk + hu
  rw [cubic_V_square k x hk, sq]
  exact hx.neg_right.mul_right (hq.mul_right hq)

theorem cubic_jacobian (k : R) (hk : k ^ 2 = 3) :
    jacobian (cubicV (C k) X) (cubicP (C k) X) = -C k * (X + C k) * (X ^ 2 + 1) := by
  have h : C k ^ 2 = (3 : R[X]) := by rw [← map_pow, hk, map_ofNat]
  unfold jacobian cubicV cubicP
  simp [derivative_mul, map_ofNat]
  linear_combination (1 + X ^ 2) * h

theorem cubic_cubic (a k x : R) (hk : k ^ 2 = 3) (ha : a ^ 2 = 4 * k) :
    H a x * (-k * (x + k) * (x ^ 2 + 1)) ^ 2 =
      -3 * oddCubic a (cubicV k x) (cubicP k x) := by
  unfold H oddCubic cubicV cubicP
  rw [ha]
  clear ha
  grind

theorem cubic_denominator_linear (K : R) : (cubicP (C K) X).coeff 1 = K := by
  unfold cubicP
  simp [coeff_one]

/-- The endomorphism `√−3` of the curve with `a² = 4k`, `k² = 3`, as a tangent coordinate. -/
theorem cubic_tangent (a k u : R) (hk : k ^ 2 = 3) (ha : a ^ 2 = 4 * k) (hu : 2 * u = 1) :
    TangentCoordinate a (-3) (cubicV (C k) X) (cubicP (C k) X) 1 := by
  have h : C k ^ 2 = (3 : R[X]) := by rw [← map_pow, hk, map_ofNat]
  have hU : (2 : R[X]) * C u = 1 := by rw [← map_ofNat C 2, ← map_mul, hu, map_one]
  refine ⟨?_, ?_, ?_, cubic_coprime _ _ _ h hU, ?_, ?_, ?_, ?_⟩
  · change constantCoeff (cubicP (C k) X) = 1
    simp [cubicP]
  · rw [cubic_V_square _ _ h, neg_mul, coeff_neg, coeff_X_mul_zero, neg_zero]
  · rw [cubic_V_square _ _ h, neg_mul, coeff_neg, coeff_X_mul]
    change -constantCoeff _ = _
    simp only [map_pow, map_add]
    simp [hk]
  · unfold cubicP
    compute_degree
  · unfold cubicV
    compute_degree
  · have top : (cubicV (C k) X).coeff (2 * 1 + 1) = -1 := by
      unfold cubicV
      compute_degree <;> norm_num [coeff_mul_X_pow', coeff_X]
    rw [top]
    exact isUnit_one.neg
  · rw [cubic_jacobian k hk, map_neg, map_ofNat]
    exact cubic_cubic _ _ _ h (by rw [← map_pow, ha, map_mul, map_ofNat])

/-- The tangent coordinate from a fourth root of 48 and an inverse of 4. -/
theorem cubic_of_fourth_root (v j : R) (hv : v ^ 4 = 48) (hj : 4 * j = 1) :
    let z := j * v ^ 2
    z ^ 2 = 3 ∧ v ^ 2 = 4 * z ∧
      TangentCoordinate v (-3) (cubicV (C z) X) (cubicP (C z) X) 1 := by
  intro z
  have hz : z ^ 2 = 3 := by
    calc
      z ^ 2 = j ^ 2 * v ^ 4 := by unfold z; ring
      _ = 3 := by rw [hv]; linear_combination 3 * (4 * j + 1) * hj
  have ha : v ^ 2 = 4 * z := by unfold z; rw [← mul_assoc, hj, one_mul]
  exact ⟨hz, ha, cubic_tangent v z (2 * j) hz ha (by linear_combination hj)⟩

#print axioms cubic_coprime
#print axioms cubic_jacobian
#print axioms cubic_cubic
#print axioms cubic_tangent
#print axioms cubic_of_fourth_root

end LeanProofs.IPRA.Algebra.DividedPowers.RationalMap
