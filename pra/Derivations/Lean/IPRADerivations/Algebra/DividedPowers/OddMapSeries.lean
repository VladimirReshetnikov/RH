import IPRADerivations.Algebra.PowerSeries.EulerUniqueness
import IPRADerivations.Algebra.DividedPowers.RationalMapIdentity

/-! # Uniqueness of the formal horizontal coordinate

The difference of two solutions with the same nonzero tangent
satisfies an Euler equation. Its coefficient at index n is multiplied
by 4 times the tangent times (2n−1). -/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.Algebra.DividedPowers.RationalMap

open PowerSeries

variable {R : Type*} [CommRing R]

structure HorizontalSeries (a t : R) (f : PowerSeries R) : Prop where
  origin : constantCoeff f = 0
  tangent : constantCoeff (derivative R f) = t
  pullback : H (C a) X * (derivative R f)^2 = C t * H (C a) f

theorem horizontal_identity (a : R) : HorizontalSeries a 1 X := by
  constructor <;> simp

theorem HorizontalSeries.unique [IsDomain R] [CharZero R] {a t : R} {f g : PowerSeries R}
    (hf : HorizontalSeries a t f) (hg : HorizontalSeries a t g) (ht : t ≠ 0) : f = g := by
  let A := (4 + 4 * X ^ 2 + C a ^ 2 * X) * (derivative R f + derivative R g)
  let B := C t * (4 + 4 * (f ^ 2 + f * g + g ^ 2) + C a ^ 2 * (f + g))
  apply sub_eq_zero.mp
  refine FormalSeries.euler_eq_zero (a := A) (b := B) ?_ ?_
  · intro n
    have na : (2 : R) * n ≠ 1 := by
      exact_mod_cast (show 2 * n ≠ 1 by omega)
    have four : (4 : R) ≠ 0 := by norm_num
    have nz := mul_ne_zero (mul_ne_zero four ht) (sub_ne_zero.mpr na)
    simp [A, B, hf.tangent, hg.tangent, hf.origin, hg.origin]
    intro eq
    apply nz
    rw [map_ofNat] at eq
    linear_combination eq
  · dsimp [A, B]
    rw [map_sub]
    have left := hf.pullback
    have right := hg.pullback
    unfold H at left right
    linear_combination left - right

#print axioms HorizontalSeries.unique

end LeanProofs.IPRA.Algebra.DividedPowers.RationalMap
