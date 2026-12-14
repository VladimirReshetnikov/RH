import IPRADerivations.Algebra.DividedPowers.RationalMapIdentity

/-! # The degree-seven map at a different marked two-torsion point

Write α = 2w − 1 with w² + 2 = w. Then α² = −7 and the new
curve has a² = 6 + 3w. The horizontal coordinate is A/B and
the multiplier of the velocity is C/B². All four polynomials
have coefficients integral in w. -/

set_option autoImplicit false
set_option maxHeartbeats 2350000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.RationalMap

variable {R : Type*} [CommRing R]

def descendedA (w x : R) :=
  -7 * x - 14 * x ^ 2 + (14 * w - 21) * x ^ 3 + (18 * w - 16) * x ^ 4 + (11 * w + 5) * x ^ 5
    + (2 * w + 6) * x ^ 6 + x ^ 7

def descendedB (w x : R) :=
  1 + (2 * w + 6) * x + (11 * w + 5) * x ^ 2 + (18 * w - 16) * x ^ 3 + (14 * w - 21) * x ^ 4
    - 14 * x ^ 5 - 7 * x ^ 6

def descendedC (w x : R) :=
  (2 * w - 1) + (8 * w - 4) * x + (19 * w + 36) * x ^ 2 + (120 * w + 172) * x ^ 3
    + (312 * w + 309) * x ^ 4 + (412 * w + 304) * x ^ 5 + (369 * w + 302) * x ^ 6
    + (412 * w + 304) * x ^ 7 + (312 * w + 309) * x ^ 8 + (120 * w + 172) * x ^ 9
    + (19 * w + 36) * x ^ 10 + (8 * w - 4) * x ^ 11 + (2 * w - 1) * x ^ 12

def descendedP (w x : R) :=
  1 + (w + 3) * x + (2 * w - 1) * x ^ 2 + (2 * w - 1) * x ^ 3

def descendedAx (w x : R) :=
  -7 - 28 * x + 3 * (14 * w - 21) * x ^ 2 + 4 * (18 * w - 16) * x ^ 3
    + 5 * (11 * w + 5) * x ^ 4 + 6 * (2 * w + 6) * x ^ 5 + 7 * x ^ 6

def descendedBx (w x : R) :=
  (2 * w + 6) + 2 * (11 * w + 5) * x + 3 * (18 * w - 16) * x ^ 2 + 4 * (14 * w - 21) * x ^ 3
    - 70 * x ^ 4 - 42 * x ^ 5

def descendedCx (w x : R) :=
  (8 * w - 4) + 2 * (19 * w + 36) * x + 3 * (120 * w + 172) * x ^ 2
    + 4 * (312 * w + 309) * x ^ 3 + 5 * (412 * w + 304) * x ^ 4 + 6 * (369 * w + 302) * x ^ 5
    + 7 * (412 * w + 304) * x ^ 6 + 8 * (312 * w + 309) * x ^ 7 + 9 * (120 * w + 172) * x ^ 8
    + 10 * (19 * w + 36) * x ^ 9 + 11 * (8 * w - 4) * x ^ 10 + 12 * (2 * w - 1) * x ^ 11

def descendedPx (w x : R) :=
  (w + 3) + 2 * (2 * w - 1) * x + 3 * (2 * w - 1) * x ^ 2

def descendedPxx (w x : R) :=
  2 * (2 * w - 1) + 6 * (2 * w - 1) * x

theorem descended_speed_square (w : R) (hw : w ^ 2 + 2 = w) :
    (2 * w - 1) ^ 2 = -7 := by
  linear_combination 4 * hw

theorem descended_initial (w : R) :
    descendedA w 0 = 0 ∧ descendedB w 0 = 1 ∧ descendedC w 0 = 2 * w - 1 ∧ descendedP w 0 = 1 := by
  simp [descendedA, descendedB, descendedC, descendedP]

theorem descended_B_square (w x : R) (hw : w ^ 2 + 2 = w) :
    descendedB w x = descendedP w x ^ 2 := by
  unfold descendedB descendedP
  grind

theorem descended_X (w x : R) (hw : w ^ 2 + 2 = w) :
    descendedB w x * descendedAx w x - descendedA w x * descendedBx w x =
      (2 * w - 1) * descendedC w x := by
  unfold descendedB descendedAx descendedA descendedBx descendedC
  grind

theorem descended_V (a w x : R) (hw : w ^ 2 + 2 = w) (ha : a ^ 2 = 6 + 3 * w) :
    (descendedB w x * descendedCx w x - 2 * descendedC w x * descendedBx w x) * H a x +
      descendedC w x * descendedB w x * K a x =
      (2 * w - 1) * descendedB w x * (2 * descendedB w x ^ 2 + 6 * descendedA w x ^ 2 +
        a ^ 2 * descendedA w x * descendedB w x) := by
  unfold H K descendedB descendedCx descendedC descendedBx descendedA
  rw [ha]
  clear ha
  grind

theorem descended_theta (a w x : R) (hw : w ^ 2 + 2 = w) (ha : a ^ 2 = 6 + 3 * w) :
    H a x * (descendedPxx w x * descendedP w x - descendedPx w x ^ 2) +
      K a x * descendedPx w x * descendedP w x =
      (7 * x + (6 + 2 * w)) * descendedP w x ^ 2 - (2 * w - 1) ^ 2 * descendedA w x := by
  unfold H K descendedPxx descendedP descendedPx descendedA
  rw [ha]
  clear ha
  grind

#print axioms descended_speed_square
#print axioms descended_initial
#print axioms descended_B_square
#print axioms descended_X
#print axioms descended_V
#print axioms descended_theta

end LeanProofs.IPRA.Algebra.DividedPowers.RationalMap
