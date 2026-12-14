import Mathlib.Tactic.LinearCombination

/-! # Differential identities for Euler addition on the translated cubic

For points (x,y), (z,w) the two coordinates of the sum have
denominators L² and L³ with L = 1 − xz. Clearing the identities
before comparing derivatives keeps the calculation valid over any
commutative ring. In particular, no division by 2 or 3 is needed. -/

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.Euler

variable {A : Type*} [CommRing A]

def den (x z : A) := 1 - x * z

def numX (a x y z w : A) :=
  (1 + x * z) * (x + z) + 2 * (y * w) + a * (x * w + y * z) + a ^ 2 * (x * z)

def numY (a x y z w : A) :=
  den x z * ((1 + x * z) * (y + w) - a * (y * w)) +
    ((3 + x * z) * (x + z) + a ^ 2 * (x * z)) * (x * w + z * y + a * (x * z))

def dDen (x z dx dz : A) := -(dx * z + x * dz)

def dNumX (a x y z w dx dy dz dw : A) :=
  let dt := dx * z + x * dz
  dt * (x + z) + (1 + x * z) * (dx + dz) + 2 * (dy * w + y * dw) +
    a * (dx * w + x * dw + (dy * z + y * dz)) + a ^ 2 * dt

def dNumY (a x y z w dx dy dz dw : A) :=
  let dt := dx * z + x * dz
  dDen x z dx dz * ((1 + x * z) * (y + w) - a * (y * w)) +
    den x z * (dt * (y + w) + (1 + x * z) * (dy + dw) - a * (dy * w + y * dw)) +
    ((dt * (x + z) + (3 + x * z) * (dx + dz) + a ^ 2 * dt) * (x * w + z * y + a * (x * z)) +
      ((3 + x * z) * (x + z) + a ^ 2 * (x * z)) * (dx * w + x * dw + (dz * y + z * dy) + a * dt))

theorem derivative_X (a x y z w r s : A)
    (h : y ^ 2 + a * x * y = x + x ^ 3) (k : w ^ 2 + a * z * w = z + z ^ 3) :
    let dx := r * (2 * y + a * x)
    let dy := r * (1 + 3 * x ^ 2 - a * y)
    let dz := s * (2 * w + a * z)
    let dw := s * (1 + 3 * z ^ 2 - a * w)
    den x z * dNumX a x y z w dx dy dz dw - 2 * dDen x z dx dz * numX a x y z w =
      (r + s) * (2 * numY a x y z w + a * den x z * numX a x y z w) := by
  dsimp only [dNumX, dDen, numX, numY, den]
  linear_combination 4 * r * z * (2 * w + a * z) * h + 4 * s * x * (2 * y + a * x) * k

private abbrev multiplier (a x z w : A) :=
  z * (a ^ 2 * z * (4 * x * z - 1) - 4 * a * w * (1 - x * z) +
    4 * x * z * (3 + z ^ 2) + 8 * z ^ 2)

theorem derivative_Y (a x y z w r s : A)
    (h : y ^ 2 + a * x * y = x + x ^ 3) (k : w ^ 2 + a * z * w = z + z ^ 3) :
    let dx := r * (2 * y + a * x)
    let dy := r * (1 + 3 * x ^ 2 - a * y)
    let dz := s * (2 * w + a * z)
    let dw := s * (1 + 3 * z ^ 2 - a * w)
    den x z * dNumY a x y z w dx dy dz dw - 3 * dDen x z dx dz * numY a x y z w =
      (r + s) * (den x z ^ 4 + 3 * numX a x y z w ^ 2 - a * den x z * numY a x y z w) := by
  dsimp only [dNumY, dDen, numX, numY, den]
  linear_combination (r * multiplier a x z w - 3 * s * (2 * w + a * z) ^ 2) * h +
    (s * multiplier a z x y - 3 * r * (2 * y + a * x) ^ 2) * k

#print axioms derivative_X
#print axioms derivative_Y

end LeanProofs.IPRA.Algebra.DividedPowers.Euler
