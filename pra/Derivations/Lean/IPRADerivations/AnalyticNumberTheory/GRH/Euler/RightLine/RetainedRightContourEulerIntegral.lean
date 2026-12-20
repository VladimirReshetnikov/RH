import IPRADerivations.AnalyticNumberTheory.Perron.OneSidedPrimeAverage
import IPRADerivations.AnalyticNumberTheory.GRH.Euler.RightLine.RetainedRightContourEulerComparison

/-! # The literal retained right-side quotient and its analytic Euler line -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedRightContourEulerIntegral

open_ipra
open Set MeasureTheory DirichletCharacter
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open GeneratedExponentTables (block)
open NonprincipalExponentCoefficient (TableMatches)
open OneSidedPerronInversion (eulerPoint)
open OneSidedHorizontalError (smoothingKernel)
open RetainedRightContourFoldReading (retainedPoleSum)
open QuarticSplitLogDerivative (derivativeCap)
open RetainedRightContourEulerComparison (pole_sum_error)
open scoped BigOperators Interval Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Integrate the logarithmic derivative error of the exact returned
retained split on the original support. -/
theorem integrated_euler_defect (y h q ordinal J k H : PTm n) (e : Fin n → ℕ)
    [NeZero (termValue q e)] (χ : DirichletCharacter ℂ (termValue q e)) (hχ : χ ≠ 1)
    (hrows : let T := entry (block q) ordinal
      0 < termValue (fstT T) e ∧ TableMatches (sndT T) q (fstT T) e χ)
    (hk : 2 ≤ termValue k e) (hH : termValue H e ≤ termValue J e+8)
    (hy : 0 < termValue y e) (hh : 0 < termValue h e)
    (height : ℝ) (ht₀ : 0 ≤ height) (htH : height ≤ termValue H e) :
    let Y := termValue y e+termValue h e
    let C := (1024+8*(derivativeCap (termValue q e) (termValue J e) : ℝ))*(1/2 : ℝ)^(termValue k e)
    ‖∫ t in -height..height,
      Complex.I*smoothingKernel (termValue y e) Y (termValue h e) (eulerPoint t)*
        (retainedPoleSum q ordinal J k e t-deriv χ.LFunction (eulerPoint t)/χ.LFunction (eulerPoint t))‖ ≤
      (2*height)*((Y : ℝ)^2*C) := by
  intro Y C
  let F := fun t => retainedPoleSum q ordinal J k e t-deriv χ.LFunction (eulerPoint t)/χ.LFunction (eulerPoint t)
  have hy' : 0 < (termValue y e : ℝ) := by exact_mod_cast hy
  have hh' : 0 < (termValue h e : ℝ) := by exact_mod_cast hh
  have hY : (Y : ℝ) = (termValue y e : ℝ)+termValue h e := by simp only [Y,Nat.cast_add]
  have hF (t : ℝ) (ht : |t| ≤ height) : ‖Complex.I * F t‖ ≤ C := by
    rw [norm_mul, Complex.norm_I, _root_.one_mul]
    exact (pole_sum_error q ordinal J k H e χ hχ hrows hk hH t (ht.trans htH)).2
  simpa only [F, _root_.mul_comm, _root_.mul_left_comm, _root_.mul_assoc] using
    OneSidedPrimeAverage.norm_euler_weighted_integral_le hy' hh' hY ht₀ (fun t => Complex.I * F t) hF

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedRightContourEulerIntegral
