import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import IPRADerivations.Algebra.DividedPowers.KummerSpeeds
import IPRADerivations.Algebra.DividedPowers.OddMapSeries

/-! # Selecting the sum on the formal Kummer line

At a nonzero tangent the linear coefficient of the pullback already
determines its multiplier. This separates the sum and difference
branches without a choice of square roots. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace LeanProofs.IPRA.Algebra.DividedPowers.RationalMap.Kummer

open PowerSeries

variable {R : Type*} [CommRing R] {a m n t : R} {f g w : PowerSeries R}

theorem differentiate (h : relation (C a) f g w = 0) :
    partialZ (C a) g w f * derivative f + partialZ (C a) w f g * derivative g +
      partialZ (C a) f g w * derivative w = 0 := by
  have two : derivative (R := R) 2 = 0 := by rw [← one_add_one_eq_two, map_add]; simp
  have eq := congrArg (derivative (R := R)) h
  unfold relation middle at eq
  simp only [map_zero, map_sub, map_add, Derivation.leibniz, smul_eq_mul,
    derivative_pow, derivative_C, Derivation.map_one_eq_zero, two] at eq
  norm_num at eq
  unfold partialZ middle
  linear_combination eq

theorem origin_derivative (zero : constantCoeff f = 0) :
    constantCoeff (derivative (H (C a) f)) = 4 * constantCoeff (derivative f) := by
  simp [H, Derivation.leibniz, zero, map_ofNat]

variable [IsDomain R] [CharZero R]

theorem cubic_ne_zero (zero : constantCoeff f = 0) (nz : constantCoeff (derivative f) ≠ 0) :
    H (C a) f ≠ 0 := by
  intro h
  have eq := origin_derivative (a := a) zero
  rw [h, map_zero, map_zero] at eq
  exact mul_ne_zero (by norm_num : (4 : R) ≠ 0) nz eq.symm

theorem multiplier (zero : constantCoeff f = 0) (nz : constantCoeff (derivative f) ≠ 0)
    (pull : H (C a) X * (derivative f)^2 = C t * H (C a) f) :
    constantCoeff (derivative f) = t := by
  have eq := congrArg constantCoeff (congrArg (derivative (R := R)) pull)
  rw [Derivation.leibniz, Derivation.leibniz, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    map_add, map_mul, map_mul, map_add, map_mul, map_mul, origin_derivative zero,
    origin_derivative constantCoeff_X] at eq
  simp [H, zero] at eq
  apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (4 : R) ≠ 0) nz)
  linear_combination eq

theorem horizontal_sum (hf : HorizontalSeries a (m^2) f) (hg : HorizontalSeries a (n^2) g)
    (hm : m ≠ 0) (hn : n ≠ 0) (sum : m+n ≠ 0)
    (rel : relation (C a) f g w = 0) (zero : constantCoeff w = 0)
    (tangent : constantCoeff (derivative w) = (m+n)^2) :
    HorizontalSeries a ((m+n)^2) w := by
  refine ⟨zero, tangent, ?_⟩
  have sx := cubic_ne_zero (a := a) constantCoeff_X (by simp)
  have sf := cubic_ne_zero (a := a) hf.origin (by rw [hf.tangent]; exact pow_ne_zero _ hm)
  have sg := cubic_ne_zero (a := a) hg.origin (by rw [hg.tangent]; exact pow_ne_zero _ hn)
  have px := hf.pullback
  have py := hg.pullback
  rw [map_pow] at px py
  have cm : C m ≠ (0 : PowerSeries R) := fun eq => hm (by simpa using congrArg constantCoeff eq)
  rcases speed_cases sx sf sg cm px py rel (differentiate rel) with pos | neg
  · rwa [map_pow, map_add]
  · rw [← map_sub C, ← map_pow C] at neg
    have eq := multiplier zero (by rw [tangent]; exact pow_ne_zero _ sum) neg
    rwa [← eq, tangent] at neg

#print axioms differentiate
#print axioms multiplier
#print axioms horizontal_sum

end LeanProofs.IPRA.Algebra.DividedPowers.RationalMap.Kummer
