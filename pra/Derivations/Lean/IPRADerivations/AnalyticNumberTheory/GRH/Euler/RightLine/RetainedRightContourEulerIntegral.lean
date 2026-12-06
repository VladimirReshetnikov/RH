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

private theorem weighted_integral_bound (K F : ℝ → ℂ) (T B C : ℝ) (hT : 0 ≤ T) (hB : 0 ≤ B)
    (hK : ∀ t ∈ Icc (-T) T, ‖K t‖ ≤ B) (hF : ∀ t ∈ Icc (-T) T, ‖F t‖ ≤ C) :
    ‖∫ t in -T..T, Complex.I*K t*F t‖ ≤ (2*T)*(B*C) := by
  have hends : -T ≤ T := neg_le_self hT
  have hk (t : ℝ) (ht : t ∈ Ι (-T) T) : ‖Complex.I*K t*F t‖ ≤ B*C := by
    rw [uIoc_of_le hends] at ht
    have ht' : t ∈ Icc (-T) T := ⟨ht.1.le,ht.2⟩
    rw [norm_mul,norm_mul,Complex.norm_I,_root_.one_mul]
    exact mul_le_mul (hK t ht') (hF t ht') (norm_nonneg _) hB
  exact (intervalIntegral.norm_integral_le_of_norm_le_const hk).trans_eq
    (by rw [abs_of_nonneg (sub_nonneg.2 hends)]; ring)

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
  let Y := termValue y e+termValue h e
  let C := (1024+8*(derivativeCap (termValue q e) (termValue J e) : ℝ))*(1/2 : ℝ)^(termValue k e)
  let K := fun t => smoothingKernel (termValue y e) Y (termValue h e) (eulerPoint t)
  let F := fun t => retainedPoleSum q ordinal J k e t-deriv χ.LFunction (eulerPoint t)/χ.LFunction (eulerPoint t)
  have hy' : 0 < (termValue y e : ℝ) := by exact_mod_cast hy
  have hh' : 0 < (termValue h e : ℝ) := by exact_mod_cast hh
  have hY : (Y : ℝ) = (termValue y e : ℝ)+termValue h e := by simp only [Y,Nat.cast_add]
  have hF (t : ℝ) (ht : t ∈ Icc (-height) height) : ‖F t‖ ≤ C :=
    (pole_sum_error q ordinal J k H e χ hχ hrows hk hH t ((abs_le.2 ht).trans htH)).2
  exact weighted_integral_bound K F height ((Y : ℝ)^2) C ht₀ (sq_nonneg _)
    (fun t _ => OneSidedRightEdgeError.kernel_norm_right hy' hh' hY t) hF

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedRightContourEulerIntegral
