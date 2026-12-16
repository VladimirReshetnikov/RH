import IPRADerivations.Algebra.DividedPowers.EulerNear
import Mathlib.RingTheory.Nilpotent.Basic

/-! # One step of additivity for multiples of a point near the origin

Let `1 − τ s` be a unit for every `s` (for instance `τ` nilpotent), `2` a unit,
and `P = (u, w)` a point of the curve with coordinates in `τ A` and
`η(P) = 2w + a u = τ v` for a unit `v`. Every denominator `1 − x z` with `x` or
`z` in `τ A` is then a unit. If `A + B` is near `C` (`EulerNear`), then
`A + (P + B)` is near `P + C`: by associativity up to nearness for `(A, B, P)`,
commutativity, and `near_add` for adding `P` to the near pair `A + B`, `C`.

In the jet ring `τ = T`, `P` is the formal point and `B, C` are multiples of it;
the step is the induction step of `[m]P + [n]P ≈ [m + n]P`. The length of the
jets is a term, so `T` is not nilpotent in the Lean sense there; `1 − T s` has
the explicit inverse `inverseProduct` instead. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.Algebra.DividedPowers.Euler

variable {A : Type*} [CommRing A]

theorem den_unit_left {τ x z x₁ : A} (hτ : ∀ s : A, IsUnit (1 - τ * s)) (hx : x = τ * x₁) :
    IsUnit (den x z) := by
  unfold den; rw [hx, mul_assoc]; exact hτ _

theorem den_unit_right {τ x z z₁ : A} (hτ : ∀ s : A, IsUnit (1 - τ * s)) (hz : z = τ * z₁) :
    IsUnit (den x z) := by
  rw [den_comm]; exact den_unit_left hτ hz

/-- `1 − τ s` is a unit for every `s` when `τ` is nilpotent. -/
theorem one_sub_unit_of_nilpotent {τ : A} {N : ℕ} (hτ : τ ^ N = 0) (s : A) : IsUnit (1 - τ * s) :=
  IsNilpotent.isUnit_one_sub ⟨N, by rw [mul_pow, hτ, zero_mul]⟩

theorem near_trans {τ y y' y'' : A} (h1 : τ * (y - y') = 0) (h2 : τ * (y' - y'') = 0) :
    τ * (y - y'') = 0 := by linear_combination h1 + h2

/-- One step: `A + B` near `C` gives `A + (P + B)` near `P + C`. -/
theorem near_step {a τ v u w u₁ w₁ xA yA xA₁ xB yB xB₁ xC yC XS YS XB' YB' XS' YS' XC' YC' : A}
    (hτ : ∀ s : A, IsUnit (1 - τ * s)) (two : IsUnit (2 : A)) (hv : IsUnit v)
    (hP : w ^ 2 + a * u * w = u + u ^ 3) (hu : u = τ * u₁) (hw : w = τ * w₁)
    (eta : 2 * w + a * u = τ * v)
    (hA : yA ^ 2 + a * xA * yA = xA + xA ^ 3) (hxA : xA = τ * xA₁)
    (hB : yB ^ 2 + a * xB * yB = xB + xB ^ 3) (hxB : xB = τ * xB₁)
    (hXS : den xA xB ^ 2 * XS = numX a xA yA xB yB) (hYS : den xA xB ^ 3 * YS = numY a xA yA xB yB)
    (nearX : XS = xC) (nearY : τ * (YS - yC) = 0)
    (hXB' : den u xB ^ 2 * XB' = numX a u w xB yB) (hYB' : den u xB ^ 3 * YB' = numY a u w xB yB)
    (hXS' : den xA XB' ^ 2 * XS' = numX a xA yA XB' YB')
    (hYS' : den xA XB' ^ 3 * YS' = numY a xA yA XB' YB')
    (hXC' : den u xC ^ 2 * XC' = numX a u w xC yC) (hYC' : den u xC ^ 3 * YC' = numY a u w xC yC) :
    XS' = XC' ∧ τ * (YS' - YC') = 0 := by
  -- `P + B` read as `B + P`
  have hXB : den xB u ^ 2 * XB' = numX a xB yB u w := by rw [den_comm, numX_comm]; exact hXB'
  have hYB : den xB u ^ 3 * YB' = numY a xB yB u w := by rw [den_comm, numY_comm]; exact hYB'
  -- `(A + B) + P`
  obtain ⟨XL, YL, hXL, hYL⟩ := exists_sum (a := a) (y := YS) (w := w) (den_unit_right (x := XS) hτ hu)
  have assoc := near_assoc two hv eta hA hB hP (den_unit_left hτ hxA) (den_unit_left hτ hxB)
    (den_unit_right hτ hu) (den_unit_left hτ hxA) (den_unit_right hτ hu) (den_unit_right hτ hu)
    (den_unit_right hτ hu) hXS hYS hXB hYB hXL hYL hXS' hYS'
  -- `C + P` read from `P + C`
  have hXC : den xC u ^ 2 * XC' = numX a xC yC u w := by rw [den_comm, numX_comm]; exact hXC'
  have hYC : den xC u ^ 3 * YC' = numY a xC yC u w := by rw [den_comm, numY_comm]; exact hYC'
  rw [nearX] at hXL hYL
  have add := near_add hu hw nearY (den_unit_right hτ hu) hXL hYL hXC hYC
  exact ⟨assoc.1.symm.trans add.1, near_trans (by linear_combination -assoc.2) add.2⟩

#print axioms den_unit_left
#print axioms near_step

end LeanProofs.IPRA.Algebra.DividedPowers.Euler
