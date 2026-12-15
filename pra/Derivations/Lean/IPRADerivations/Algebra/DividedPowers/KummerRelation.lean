import IPRADerivations.Algebra.DividedPowers.RationalMapIdentity

/-! # The addition relation on the Kummer line

For fixed horizontal coordinates x and y, the coordinates of the
sum and difference are the two roots in z. The symmetric equation
lets us interchange the three arguments. The discriminant is the
product of the two velocity squares. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.Algebra.DividedPowers.RationalMap.Kummer

variable {R : Type*} [CommRing R]

def middle (a x y : R) := 2 * (x + y) * (1 + x*y) + a^2 * x*y

def relation (a x y z : R) := (1 - x*y)^2 * z^2 - middle a x y * z + (x-y)^2

def partialZ (a x y z : R) := 2 * (1 - x*y)^2 * z - middle a x y

theorem swap (a x y z : R) : relation a x y z = relation a y x z := by
  unfold relation middle
  ring

theorem rotate (a x y z : R) : relation a x y z = relation a y z x := by
  unfold relation middle
  ring

theorem discriminant (a x y : R) :
    middle a x y ^ 2 - 4 * (1 - x*y)^2 * (x-y)^2 = H a x * H a y := by
  unfold middle H
  ring

variable {a x y z w : R}

theorem partial_sq (h : relation a x y z = 0) :
    partialZ a x y z ^ 2 = H a x * H a y := by
  rw [← discriminant]
  unfold partialZ
  unfold relation at h
  linear_combination 4 * (1 - x*y)^2 * h

theorem other_root (h : relation a x y z = 0)
    (sum : (1 - x*y)^2 * (w + z) = middle a x y) :
    relation a x y w = 0 ∧ (1 - x*y)^2 * w * z = (x-y)^2 := by
  unfold relation at *
  constructor
  · linear_combination h + (w-z) * sum
  · linear_combination z * sum - h

theorem diagonal (a x : R) : middle a x x = H a x := by
  unfold middle H
  ring

theorem origin (a x : R) : relation a x 0 x = 0 := by
  unfold relation middle
  ring

#print axioms rotate
#print axioms partial_sq
#print axioms other_root

end LeanProofs.IPRA.Algebra.DividedPowers.RationalMap.Kummer
