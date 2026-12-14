import Mathlib.Tactic.Ring
import IPRADerivations.Algebra.SeriesExpr
import IPRADerivations.Algebra.DividedPowers.EulerIdentity

/-! # Series expressions for the cleared Euler identities

Represent the two remainders by fixed polynomials in the input
coordinates, the curve coefficient and the proposed output.
The tangent computation treats the curve coefficient as constant. -/

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace LeanProofs.IPRA.Algebra.DividedPowers.Euler

open SeriesExpr

variable {T A : Type} [CommRing A]

def denExpr (x z : T) : SeriesExpr T :=
  1 - atom x * atom z

def numXExpr (a x y z w : T) : SeriesExpr T :=
  let t := atom x * atom z
  (1 + t) * (atom x + atom z) + (1 + 1) * (atom y * atom w) +
    atom a * (atom x * atom w + atom y * atom z) + atom a * atom a * t

def numYExpr (a x y z w : T) : SeriesExpr T :=
  let t := atom x * atom z
  denExpr x z * ((1 + t) * (atom y + atom w) - atom a * (atom y * atom w)) +
    ((1 + 1 + 1 + t) * (atom x + atom z) + atom a * atom a * t) *
      (atom x * atom w + atom z * atom y + atom a * t)

def xError (a x y z w X : T) : SeriesExpr T :=
  let L := denExpr x z
  L * L * atom X - numXExpr a x y z w

def yError (a x y z w Y : T) : SeriesExpr T :=
  let L := denExpr x z
  L * L * L * atom Y - numYExpr a x y z w

private theorem expr_add (u v : SeriesExpr T) : u + v = .sum u v := rfl
private theorem expr_sub (u v : SeriesExpr T) : u - v = .sum u (.neg v) := rfl
private theorem expr_mul (u v : SeriesExpr T) : u * v = .prod u v := rfl
private theorem expr_one : (1 : SeriesExpr T) = .unit := rfl

theorem value_xError (v : T → A) (a x y z w X : T) :
    value v (xError a x y z w X) =
      den (v x) (v z) ^ 2 * v X - numX (v a) (v x) (v y) (v z) (v w) := by
  simp only [xError, numXExpr, denExpr, expr_add, expr_sub, expr_mul, expr_one,
    value, numX, den]
  ring

theorem value_yError (v : T → A) (a x y z w Y : T) :
    value v (yError a x y z w Y) =
      den (v x) (v z) ^ 3 * v Y - numY (v a) (v x) (v y) (v z) (v w) := by
  simp only [yError, numYExpr, denExpr, expr_add, expr_sub, expr_mul, expr_one,
    value, numY, den]
  ring

theorem tangent_xError (v d : T → A) (a x y z w X : T) (ha : d a = 0) :
    tangent v d (xError a x y z w X) =
      2 * den (v x) (v z) * dDen (v x) (v z) (d x) (d z) * v X + den (v x) (v z) ^ 2 * d X -
        dNumX (v a) (v x) (v y) (v z) (v w) (d x) (d y) (d z) (d w) := by
  simp only [xError, numXExpr, denExpr, expr_add, expr_sub, expr_mul, expr_one,
    tangent, value, ha, dNumX, den, dDen]
  ring

theorem tangent_yError (v d : T → A) (a x y z w Y : T) (ha : d a = 0) :
    tangent v d (yError a x y z w Y) =
      3 * den (v x) (v z) ^ 2 * dDen (v x) (v z) (d x) (d z) * v Y + den (v x) (v z) ^ 3 * d Y -
        dNumY (v a) (v x) (v y) (v z) (v w) (d x) (d y) (d z) (d w) := by
  simp only [yError, numYExpr, denExpr, expr_add, expr_sub, expr_mul, expr_one,
    tangent, value, ha, dNumY, den, dDen]
  ring

#print axioms value_xError
#print axioms value_yError
#print axioms tangent_xError
#print axioms tangent_yError

end LeanProofs.IPRA.Algebra.DividedPowers.Euler
