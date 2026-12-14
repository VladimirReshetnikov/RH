import IPRADerivations.Algebra.DividedPowers.RationalMapIdentity

/-! # A quadratic rational map at discriminant −7

The speed ω satisfies ω² − ω + 2 = 0. With i² = −1, the translated
cubic has parameter a² = −3i(2ω − 1). Write the map and its three
derivatives in coefficient order so each uses at most three rows.
The identities hold in every commutative ring with these relations. -/

set_option autoImplicit false
set_option maxHeartbeats 1150000

namespace LeanProofs.IPRA.Algebra.DividedPowers.RationalMap

variable {R : Type*} [CommRing R]

def quadA (i ω x : R) := (ω - 2) * x + i * (ω + 1) * x ^ 2

def quadB (i ω x : R) := 1 + (-2 * i * ω) * x + (2 - ω) * x ^ 2

def quadC (i ω x : R) := ω + i * (3 - ω) * x + ω * x ^ 2

def quadAx (i ω x : R) := ω - 2 + 2 * (i * (ω + 1)) * x

def quadBx (i ω x : R) := -2 * i * ω + 2 * (2 - ω) * x

def quadCx (i ω x : R) := i * (3 - ω) + 2 * ω * x

theorem quadratic_X (i ω x : R) (hi : i ^ 2 = -1) (hw : ω ^ 2 = ω - 2) :
    quadB i ω x * quadAx i ω x - quadA i ω x * quadBx i ω x = ω * quadC i ω x := by
  unfold quadA quadB quadC quadAx quadBx
  grind

theorem quadratic_V (a i ω x : R) (hi : i ^ 2 = -1) (hw : ω ^ 2 = ω - 2)
    (ha : a ^ 2 = -3 * i * (2 * ω - 1)) :
    (quadB i ω x * quadCx i ω x - 2 * quadC i ω x * quadBx i ω x) * H a x +
      quadC i ω x * quadB i ω x * K a x =
      ω * quadB i ω x * (2 * quadB i ω x ^ 2 + 6 * quadA i ω x ^ 2 +
        a ^ 2 * quadA i ω x * quadB i ω x) := by
  unfold quadA quadB quadC quadBx quadCx H K
  rw [ha]
  clear ha
  grind

#print axioms quadratic_X
#print axioms quadratic_V

end LeanProofs.IPRA.Algebra.DividedPowers.RationalMap
