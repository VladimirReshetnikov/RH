import IPRADerivations.Algebra.DividedPowers.RationalMapIdentity

/-! # The degree-seven action at discriminant −7

Write k² = 7, i² = −1 and a² = 3k. The speed is ik. The first
coordinate is A/B and the velocity multiplier is C/B². The square
root P of B also supplies the polynomial for the theta quotient.
The coefficients below are given in increasing order of degree. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4800

namespace LeanProofs.IPRA.Algebra.DividedPowers.RationalMap

variable {R : Type*} [CommRing R]

def septicA (k x : R) :=
  -(7 * x + 14 * k * x ^ 2 + 77 * x ^ 3 + 30 * k * x ^ 4 +
    42 * x ^ 5 + 4 * k * x ^ 6 + x ^ 7)

def septicB (k x : R) :=
  1 + 4 * k * x + 42 * x ^ 2 + 30 * k * x ^ 3 + 77 * x ^ 4 + 14 * k * x ^ 5 + 7 * x ^ 6

def septicC (i k x : R) :=
  i * (k + 28 * x + 47 * k * x ^ 2 + 316 * x ^ 3 + 201 * k * x ^ 4 + 668 * x ^ 5 +
    267 * k * x ^ 6 + 668 * x ^ 7 + 201 * k * x ^ 8 + 316 * x ^ 9 + 47 * k * x ^ 10 +
    28 * x ^ 11 + k * x ^ 12)

def septicAx (k x : R) :=
  -(7 + 28 * k * x + 231 * x ^ 2 + 120 * k * x ^ 3 + 210 * x ^ 4 + 24 * k * x ^ 5 + 7 * x ^ 6)

def septicBx (k x : R) :=
  4 * k + 84 * x + 90 * k * x ^ 2 + 308 * x ^ 3 + 70 * k * x ^ 4 + 42 * x ^ 5

def septicCx (i k x : R) :=
  i * (28 + 94 * k * x + 948 * x ^ 2 + 804 * k * x ^ 3 + 3340 * x ^ 4 + 1602 * k * x ^ 5 +
    4676 * x ^ 6 + 1608 * k * x ^ 7 + 2844 * x ^ 8 + 470 * k * x ^ 9 + 308 * x ^ 10 +
    12 * k * x ^ 11)

def septicP (k x : R) := 1 + 2 * k * x + 7 * x ^ 2 + k * x ^ 3

def septicPx (k x : R) := 2 * k + 14 * x + 3 * k * x ^ 2

def septicPxx (k x : R) := 14 + 6 * k * x

theorem septic_P_zero (k : R) : septicP k 0 = 1 := by
  simp [septicP]

theorem septic_initial (i k : R) :
    septicA k 0 = 0 ∧ septicB k 0 = 1 ∧ septicC i k 0 = i * k := by
  simp [septicA, septicB, septicC]

theorem septic_A_square (k x : R) (hk : k ^ 2 = 7) :
    septicA k x = -x * (k + 7 * x + 2 * k * x ^ 2 + x ^ 3) ^ 2 := by
  unfold septicA
  grind

theorem septic_B_square (k x : R) (hk : k ^ 2 = 7) :
    septicB k x = septicP k x ^ 2 := by
  unfold septicB septicP
  grind

theorem septic_C_factor (i k x : R) (hk : k ^ 2 = 7) :
    septicC i k x = i * (k + 7 * x + 2 * k * x ^ 2 + x ^ 3) * septicP k x *
      (1 + k * x + 3 * x ^ 2 + k * x ^ 3 + 3 * x ^ 4 + k * x ^ 5 + x ^ 6) := by
  unfold septicC septicP
  grind

theorem septic_X (i k x : R) (hi : i ^ 2 = -1) (hk : k ^ 2 = 7) :
    septicB k x * septicAx k x - septicA k x * septicBx k x = i * k * septicC i k x := by
  unfold septicB septicAx septicA septicBx septicC
  grind

theorem septic_V (a i k x : R) (hk : k ^ 2 = 7) (ha : a ^ 2 = 3 * k) :
    (septicB k x * septicCx i k x - 2 * septicC i k x * septicBx k x) * H a x +
      septicC i k x * septicB k x * K a x =
      i * k * septicB k x * (2 * septicB k x ^ 2 + 6 * septicA k x ^ 2 +
        a ^ 2 * septicA k x * septicB k x) := by
  unfold H K septicB septicCx septicC septicBx septicA
  rw [ha]
  clear ha
  grind

theorem septic_theta (a i k x : R) (hi : i ^ 2 = -1) (hk : k ^ 2 = 7) (ha : a ^ 2 = 3 * k) :
    H a x * (septicPxx k x * septicP k x - septicPx k x ^ 2) +
      K a x * septicPx k x * septicP k x =
      (7 * x + 4 * k) * septicP k x ^ 2 - (i * k) ^ 2 * septicA k x := by
  unfold H K septicPxx septicPx septicP septicA
  rw [ha, mul_pow, hi, hk]
  clear ha hi
  grind

/-- Reduction modulo k retains the leading unit i in the velocity.
Allow a² = 0 here, since reduction modulo k need not give a field. -/
theorem septic_reduction (a i x : R) (h7 : (7 : R) = 0) (ha : a ^ 2 = 0) :
    septicA 0 x = -x ^ 7 ∧ septicP 0 x = 1 ∧ septicB 0 x = 1 ∧
      septicC i 0 x = i * H a x ^ 3 := by
  unfold septicA septicP septicB septicC H
  rw [ha]
  grind

/-- In characteristic seven, 4 is the inverse of 2. The translated
second coordinate has an extra nilpotent term until a itself vanishes. -/
theorem septic_residue (a i x y : R) (h7 : (7 : R) = 0) (ha : a ^ 2 = 0)
    (h : y ^ 2 + a * x * y = x + x ^ 3) :
    4 * (septicC i 0 x * (2 * y + a * x) - a * septicA 0 x) = i * y ^ 7 + 4 * a * x ^ 7 := by
  obtain ⟨hA, _, _, hC⟩ := septic_reduction a i x h7 ha
  rw [hA, hC, ← velocity_sq a x y h]
  clear hA hC h
  grind

#print axioms septic_P_zero
#print axioms septic_initial
#print axioms septic_A_square
#print axioms septic_B_square
#print axioms septic_C_factor
#print axioms septic_X
#print axioms septic_V
#print axioms septic_theta
#print axioms septic_reduction
#print axioms septic_residue

end LeanProofs.IPRA.Algebra.DividedPowers.RationalMap
