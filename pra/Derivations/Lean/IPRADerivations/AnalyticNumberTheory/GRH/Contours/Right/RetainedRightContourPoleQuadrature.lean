import IPRADerivations.AnalyticNumberTheory.Perron.OneSidedEulerPoleSums
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Right.RetainedRightContourQuadrature

/-! # Explicit right-contour quadrature costs for each root occurrence -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedRightContourPoleQuadrature

open Set MeasureTheory Complex
open OneSidedPerronInversion (eulerPoint eulerPoint_re)
open OneSidedHorizontalError (smoothingKernel)
open scoped Interval BigOperators

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue)
open RetainedRightContourQuadrature (sampledWindow sampled_window_error)

variable {n : ℕ}

/-- Apply the actual right-window quadrature to a sum over the returned
root indices once their continuous clearance is supplied. -/
theorem sampled_window_poles_error {ι : Type*} (p y h S H U : PTm n) (e : Fin n → ℕ)
    (roots : Finset ι) (α : ι → ℂ) (η : ℝ)
    (hy : 0 < termValue y e) (hh : 0 < termValue h e) (hS : 0 < termValue S e)
    (hU : termValue U e ≤ termValue S e*termValue H e) (hη : 0 < η)
    (hclear : ∀ t ∈ Icc (-(termValue U e : ℝ)/termValue S e) ((termValue U e : ℝ)/termValue S e),
      ∀ i ∈ roots, η ≤ ‖eulerPoint t-α i‖) :
    let s := termValue S e
    let u := termValue U e
    let T := (u : ℝ)/s
    let Y := termValue y e+termValue h e
    let B := (roots.card : ℝ)/η
    let L := (3*((Y : ℝ)^4+(termValue y e : ℝ)^4)/(termValue h e : ℝ))*B +
      (Y : ℝ)^2*((roots.card : ℝ)/η^2)
    let g := poleSum roots α
    let F := fun t => Complex.I*smoothingKernel (termValue y e) Y (termValue h e) (eulerPoint t)*g t
    ‖(∫ t in -T..T, F t) - sampledWindow p y h S H U e g‖ ≤
      (2*(u : ℝ))*(L/(s : ℝ)^2+
        B*((Y : ℝ)^3+(termValue y e : ℝ)^3)/
          (6*(termValue h e : ℝ)*s*(2 : ℝ)^(termValue p e))) := by
  intro s u T Y B L g F
  have hL : 0 ≤ L := by positivity
  have clear (t : ℝ) (ht : t ∈ Icc (-T) T) : ∀ i ∈ roots, η ≤ ‖eulerPoint t-α i‖ :=
    hclear t (by simpa only [T, u, s, neg_div] using ht)
  have hlip (t : ℝ) (ht : t ∈ Icc (-T) T) (v : ℝ) (hv : v ∈ Icc (-T) T) : ‖F t-F v‖ ≤ L*|t-v| :=
    weighted_pole_sum_change roots α _ _ hy hh η t v hη (clear t ht) (clear v hv)
  have hc : ContinuousOn F (Icc (-T) T) :=
    (lipschitzOnWith_iff_dist_le_mul (K := ⟨L, hL⟩).2 fun t ht v hv => by
      change dist (F t) (F v) ≤ L*dist t v; simpa only [dist_eq_norm, Real.norm_eq_abs] using hlip t ht v hv).continuousOn
  exact sampled_window_error p y h S H U e g B L hy hh hS hU hL hc hlip
    (fun t ht => pole_sum_cap roots α η t hη (clear t ht))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedRightContourPoleQuadrature
