import IPRADerivations.AnalyticNumberTheory.Perron.OneSidedUnsmoothing
import IPRADerivations.Analysis.Complex.Contours.OneSidedHorizontalError
import IPRADerivations.Analysis.Complex.Contours.OneSidedRectangleResidues
import Mathlib.NumberTheory.LSeries.Nonvanishing

/-!
# The exact principal correction on the one-sided contour

The removable regularization of the possibly imprimitive principal L
function adds a reciprocal logarithmic derivative at one. Its signed
contour contribution has positive sign and its kernel value is the
linear main term averaged over the smoothing interval.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OneSidedPrincipalPole

open Complex MeasureTheory Set DirichletCharacter
open OneSidedPerronInversion (eulerPoint eulerPoint_re eulerPoint_ne_one)
open OneSidedHorizontalError (smoothingKernel)
open OneSidedPrimeAverage (finitePrimePowerStep euler_smoothed_stepAverage_exact)
open OneSidedUnsmoothing (unsmoothing_bound)
open scoped BigOperators Interval

/-- The identity holds away from the pole and the zeros of the original L function. -/
theorem logDeriv_principal_correction (q : ℕ) [NeZero q] {z : ℂ}
    (hz : z ≠ 1) (hL : LFunctionTrivChar q z ≠ 0) :
    -deriv (LFunctionTrivChar₁ q) z / LFunctionTrivChar₁ q z + 1/(z-1) =
      -deriv (LFunctionTrivChar q) z / LFunctionTrivChar q z := by
  rw [deriv_LFunctionTrivChar₁_apply_of_ne_one q hz, LFunctionTrivChar₁, Function.update_of_ne hz]
  field_simp [sub_ne_zero.mpr hz,hL]
  ring

/-- The correction on the whole Euler line, for every principal modulus. -/
theorem logDeriv_principal_euler_line (q : ℕ) [NeZero q] (t : ℝ) :
    -deriv (LFunctionTrivChar₁ q) (eulerPoint t) / LFunctionTrivChar₁ q (eulerPoint t) +
      1/(eulerPoint t-1) =
      -deriv (LFunctionTrivChar q) (eulerPoint t) / LFunctionTrivChar q (eulerPoint t) :=
  logDeriv_principal_correction q (eulerPoint_ne_one t)
    (DirichletCharacter.LFunction_ne_zero_of_one_le_re 1 (Or.inr (eulerPoint_ne_one t)) (by simp [eulerPoint_re]))

/-- The same principal integrand with its regularized derivative reads
back to the exact smoothed prime-power average. -/
theorem principal_euler_smoothed_average (q : ℕ) [NeZero q] (y Y : ℕ)
    (hy : 0 < y) (hyY : y ≤ Y) {h : ℝ} (hh : 0 < h) :
    let F := LFunctionTrivChar₁ q
    (∫ t : ℝ, smoothingKernel y Y h (eulerPoint t)*
      (-deriv F (eulerPoint t)/F (eulerPoint t)+1/(eulerPoint t-1)))/
      ((2*Real.pi : ℝ) : ℂ) =
        (∫ v : ℝ in (y : ℝ)..(Y : ℝ), finitePrimePowerStep (1 : DirichletCharacter ℂ q) Y v)/(h : ℂ) := by
  simp_rw [logDeriv_principal_euler_line q]
  exact euler_smoothed_stepAverage_exact (1 : DirichletCharacter ℂ q) y Y hy hyY hh

/-- Removing the average adds the original cutoff error and half the
smoothing interval to the centered main term. -/
theorem principal_unsmoothing_bound {q : ℕ} (χ : DirichletCharacter ℂ q) (y H : ℕ)
    (hH : 0 < H) :
    ‖(∑ n ∈ Finset.range (y+1), χ n*(ArithmeticFunction.vonMangoldt n : ℝ))-(y : ℂ)‖ ≤
      ‖(∫ v : ℝ in (y : ℝ)..((y+H : ℕ) : ℝ), finitePrimePowerStep χ (y+H) v)/(H : ℂ)-
        ((y : ℝ)+(H : ℝ)/2 : ℝ)‖ +
        (H : ℝ)*Real.log (y+H : ℕ)+(H : ℝ)/2 := by
  let S := ∑ n ∈ Finset.range (y+1), χ n*(ArithmeticFunction.vonMangoldt n : ℝ)
  let A := (∫ v : ℝ in (y : ℝ)..((y+H : ℕ) : ℝ), finitePrimePowerStep χ (y+H) v)/(H : ℂ)
  let M : ℂ := ((y : ℝ)+(H : ℝ)/2 : ℝ)
  have hEq : S-(y : ℂ) = (A-M)+(S-A)+(M-y) := by ring
  have hnorm : ‖M-y‖ = (H : ℝ)/2 := by
    have h : M-y = (((H : ℝ)/2 : ℝ) : ℂ) := by
      dsimp [M]
      push_cast
      ring
    rw [h,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  have hdiff : ‖S-A‖ ≤ (H : ℝ)*Real.log (y+H : ℕ) := by
    rw [norm_sub_rev]
    exact unsmoothing_bound χ y H hH
  rw [hEq]
  linarith only [norm_add_le ((A-M)+(S-A)) (M-y), norm_add_le (A-M) (S-A), hnorm, hdiff]

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OneSidedPrincipalPole
