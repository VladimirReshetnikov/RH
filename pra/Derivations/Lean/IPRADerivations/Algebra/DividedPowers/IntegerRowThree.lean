import IPRADerivations.Algebra.DividedPowers.RationalMapIdentity

/-! # Polynomial certificates for the integer row through three

For every translated cubic `y² + a x y = x + x³` over any commutative ring,
give the explicit rational map triples `(A, B, C)` and square roots `P` of `B`
for integer speeds `1`, `2` and `3`, prove their differential and theta
identities (`c₁ = c₂ = c₃ = 0`), verify the integer-row Euler recurrence
steps `P₂ = P₁² − x A₁` and `P₃ P₁ = P₂² − x A₂`, specialize `[3]` to the
discriminant `−7` parameter `a² = 3 k`, and prove the Frobenius reduction and
curve residue at characteristic three (`b₃ = −1, ν = 9`). -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4800

namespace LeanProofs.IPRA.Algebra.DividedPowers.RationalMap

variable {R : Type*} [CommRing R]

/-! ## Speed one -/

def oneA (x : R) : R := x

def oneP : R := 1

def oneB : R := 1

def oneC : R := 1

/-! ## Speed two -/

def twoP (x : R) : R := 1 - x ^ 2

def twoPx (x : R) : R := -2 * x

def twoPxx : R := -2

def twoB (x : R) : R := 1 - 2 * x ^ 2 + x ^ 4

def twoBx (x : R) : R := -4 * x + 4 * x ^ 3

def twoA (a x : R) : R := 4 * x + a ^ 2 * x ^ 2 + 4 * x ^ 3

def twoAx (a x : R) : R := 4 + 2 * a ^ 2 * x + 12 * x ^ 2

def twoC (a x : R) : R :=
  2 + a ^ 2 * x + 10 * x ^ 2 - 10 * x ^ 4 - a ^ 2 * x ^ 5 - 2 * x ^ 6

def twoCx (a x : R) : R :=
  a ^ 2 + 20 * x - 40 * x ^ 3 - 5 * a ^ 2 * x ^ 4 - 12 * x ^ 5

theorem two_P_zero : (twoP (0 : R)) = 1 := by
  simp [twoP]

theorem two_initial (a : R) :
    twoA a 0 = 0 ∧ twoB (0 : R) = 1 ∧ twoC a 0 = 2 := by
  simp [twoA, twoB, twoC]

theorem two_B_square (x : R) : twoB x = twoP x ^ 2 := by
  unfold twoB twoP
  ring

theorem two_X (a x : R) :
    twoB x * twoAx a x - twoA a x * twoBx x = 2 * twoC a x := by
  unfold twoB twoAx twoA twoBx twoC
  ring

theorem two_V (a x : R) :
    (twoB x * twoCx a x - 2 * twoC a x * twoBx x) * H a x +
      twoC a x * twoB x * K a x =
      2 * twoB x * (2 * twoB x ^ 2 + 6 * twoA a x ^ 2 + a ^ 2 * twoA a x * twoB x) := by
  unfold H K twoB twoCx twoC twoBx twoA
  ring

theorem two_theta (a x : R) :
    H a x * (twoPxx * twoP x - twoPx x ^ 2) + K a x * twoPx x * twoP x =
      4 * x * twoP x ^ 2 - (2 : R) ^ 2 * twoA a x := by
  unfold H K twoPxx twoPx twoP twoA
  ring

/-! ## Speed three -/

def threeP (a x : R) : R := 1 - 6 * x ^ 2 - a ^ 2 * x ^ 3 - 3 * x ^ 4

def threePx (a x : R) : R := -12 * x - 3 * a ^ 2 * x ^ 2 - 12 * x ^ 3

def threePxx (a x : R) : R := -12 - 6 * a ^ 2 * x - 36 * x ^ 2

def threeN (a x : R) : R := 3 + a ^ 2 * x + 6 * x ^ 2 - x ^ 4

def threeB (a x : R) : R :=
  1 - 12 * x ^ 2 - 2 * a ^ 2 * x ^ 3 + 30 * x ^ 4 + 12 * a ^ 2 * x ^ 5 +
    (36 + a ^ 4) * x ^ 6 + 6 * a ^ 2 * x ^ 7 + 9 * x ^ 8

def threeBx (a x : R) : R :=
  -24 * x - 6 * a ^ 2 * x ^ 2 + 120 * x ^ 3 + 60 * a ^ 2 * x ^ 4 +
    6 * (36 + a ^ 4) * x ^ 5 + 42 * a ^ 2 * x ^ 6 + 72 * x ^ 7

def threeA (a x : R) : R :=
  9 * x + 6 * a ^ 2 * x ^ 2 + (36 + a ^ 4) * x ^ 3 + 12 * a ^ 2 * x ^ 4 +
    30 * x ^ 5 - 2 * a ^ 2 * x ^ 6 - 12 * x ^ 7 + x ^ 9

def threeAx (a x : R) : R :=
  9 + 12 * a ^ 2 * x + 3 * (36 + a ^ 4) * x ^ 2 + 48 * a ^ 2 * x ^ 3 +
    150 * x ^ 4 - 12 * a ^ 2 * x ^ 5 - 84 * x ^ 6 + 9 * x ^ 8

def threeC (a x : R) : R :=
  3 + 4 * a ^ 2 * x + (72 + a ^ 4) * x ^ 2 + 28 * a ^ 2 * x ^ 3 -
    364 * x ^ 4 - 364 * a ^ 2 * x ^ 5 - (1288 + 105 * a ^ 4) * x ^ 6 -
    (692 * a ^ 2 + 16 * a ^ 6) * x ^ 7 - (942 + 176 * a ^ 4 + a ^ 8) * x ^ 8 -
    (692 * a ^ 2 + 16 * a ^ 6) * x ^ 9 - (1288 + 105 * a ^ 4) * x ^ 10 -
    364 * a ^ 2 * x ^ 11 - 364 * x ^ 12 + 28 * a ^ 2 * x ^ 13 +
    (72 + a ^ 4) * x ^ 14 + 4 * a ^ 2 * x ^ 15 + 3 * x ^ 16

def threeCx (a x : R) : R :=
  4 * a ^ 2 + 2 * (72 + a ^ 4) * x + 84 * a ^ 2 * x ^ 2 -
    1456 * x ^ 3 - 1820 * a ^ 2 * x ^ 4 - 6 * (1288 + 105 * a ^ 4) * x ^ 5 -
    7 * (692 * a ^ 2 + 16 * a ^ 6) * x ^ 6 - 8 * (942 + 176 * a ^ 4 + a ^ 8) * x ^ 7 -
    9 * (692 * a ^ 2 + 16 * a ^ 6) * x ^ 8 - 10 * (1288 + 105 * a ^ 4) * x ^ 9 -
    4004 * a ^ 2 * x ^ 10 - 4368 * x ^ 11 + 364 * a ^ 2 * x ^ 12 +
    14 * (72 + a ^ 4) * x ^ 13 + 60 * a ^ 2 * x ^ 14 + 48 * x ^ 15

theorem three_P_zero (a : R) : threeP a 0 = 1 := by
  simp [threeP]

theorem three_initial (a : R) :
    threeA a 0 = 0 ∧ threeB a 0 = 1 ∧ threeC a 0 = 3 := by
  simp [threeA, threeB, threeC]

theorem three_A_square (a x : R) : threeA a x = x * threeN a x ^ 2 := by
  unfold threeA threeN
  ring

theorem three_B_square (a x : R) : threeB a x = threeP a x ^ 2 := by
  unfold threeB threeP
  ring

theorem three_X (a x : R) :
    threeB a x * threeAx a x - threeA a x * threeBx a x = 3 * threeC a x := by
  unfold threeB threeAx threeA threeBx threeC
  ring

theorem three_V (a x : R) :
    (threeB a x * threeCx a x - 2 * threeC a x * threeBx a x) * H a x +
      threeC a x * threeB a x * K a x =
      3 * threeB a x * (2 * threeB a x ^ 2 + 6 * threeA a x ^ 2 +
        a ^ 2 * threeA a x * threeB a x) := by
  unfold H K threeB threeCx threeC threeBx threeA
  ring

theorem three_theta (a x : R) :
    H a x * (threePxx a x * threeP a x - threePx a x ^ 2) +
      K a x * threePx a x * threeP a x =
      9 * x * threeP a x ^ 2 - (3 : R) ^ 2 * threeA a x := by
  unfold H K threePxx threePx threeP threeA
  ring

/-! ## Integer-row Euler grid steps -/

theorem integer_grid_two (x : R) :
    twoP x * (1 : R) = (oneP : R) ^ 2 - x * oneA x := by
  unfold twoP oneP oneA
  ring

theorem integer_grid_three (a x : R) :
    threeP a x * (oneP : R) = twoP x ^ 2 - x * twoA a x := by
  unfold threeP oneP twoP twoA
  ring

/-! ## Discriminant `−7` specialization (`a² = 3 k`) and reduction at `π = 3` -/

theorem septic_three_P_A (a k x : R) (ha : a ^ 2 = 3 * k) :
    threeP a x = 1 - 6 * x ^ 2 - 3 * k * x ^ 3 - 3 * x ^ 4 ∧
      threeA a x = x * (3 + 3 * k * x + 6 * x ^ 2 - x ^ 4) ^ 2 := by
  refine ⟨?_, ?_⟩
  · unfold threeP
    rw [ha]
  · rw [three_A_square]
    unfold threeN
    rw [ha]

/-- At `π = 3` with `a² = 0` (as for `a² = 3 k`), multiplication by `3` reduces
to `(P₃, B₃, A₃, C₃) = (1, 1, x⁹, −H⁴)`, matching `(π, ν, b_π) = (3, 9, −1)`. -/
theorem three_reduction (a x : R) (h3 : (3 : R) = 0) (ha : a ^ 2 = 0) :
    threeA a x = x ^ 9 ∧ threeP a x = 1 ∧ threeB a x = 1 ∧
      threeC a x = -H a x ^ 4 := by
  have ha4 : a ^ 4 = 0 := by
    calc a ^ 4 = (a ^ 2) ^ 2 := by ring
    _ = 0 := by rw [ha]; ring
  have ha6 : a ^ 6 = 0 := by
    calc a ^ 6 = (a ^ 2) ^ 3 := by ring
    _ = 0 := by rw [ha]; ring
  have ha8 : a ^ 8 = 0 := by
    calc a ^ 8 = (a ^ 2) ^ 4 := by ring
    _ = 0 := by rw [ha]; ring
  unfold threeA threeP threeB threeC H
  rw [ha, ha4, ha6, ha8]
  grind

/-- In characteristic three, `2` is its own inverse and `b₃ = −1` gives the ninth-power
Frobenius action with the nilpotent `a x⁹` shift on the translated second coordinate. -/
theorem three_residue (a x y : R) (h3 : (3 : R) = 0) (ha : a ^ 2 = 0)
    (h : y ^ 2 + a * x * y = x + x ^ 3) :
    2 * (threeC a x * (2 * y + a * x) - a * threeA a x) = -y ^ 9 + a * x ^ 9 := by
  obtain ⟨hA, _, _, hC⟩ := three_reduction a x h3 ha
  rw [hA, hC, ← velocity_sq a x y h]
  clear hA hC h
  grind

#print axioms two_initial
#print axioms two_B_square
#print axioms two_X
#print axioms two_V
#print axioms two_theta
#print axioms three_initial
#print axioms three_A_square
#print axioms three_B_square
#print axioms three_X
#print axioms three_V
#print axioms three_theta
#print axioms integer_grid_two
#print axioms integer_grid_three
#print axioms septic_three_P_A
#print axioms three_reduction
#print axioms three_residue

end LeanProofs.IPRA.Algebra.DividedPowers.RationalMap
