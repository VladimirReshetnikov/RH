import IPRADerivations.Analysis.Integration.Quadrature.EqualMesh
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Right.RetainedRightContourKernelReading

/-! # Finite quadrature on the original rational right-contour window -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedRightContourQuadrature

open Set MeasureTheory
open scoped Interval BigOperators

export LeanProofs.IPRA.Analysis.EqualMesh (equal_mesh_error)
open LeanProofs.IPRA.Analysis.EqualMesh (sampled_error)

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue)
open OneSidedPerronInversion (eulerPoint)
open OneSidedHorizontalError (smoothingKernel)
open RetainedRightContourRootSum (rowWeight)
open RetainedRightContourKernelReading (ordinate row_weight_error)
open StandardGaussian (readGaussian)
open StandardGaussianFiniteFolds (eval_numeral)

variable {n : ℕ}

/-- Abscissae of the original restricted mesh, measured in the height variable. -/
noncomputable def windowNode (S U i : ℕ) : ℝ := -(U : ℝ)/S+(i : ℝ)/S

/-- Use the actual kernel weight program at each consecutive row of the window. -/
noncomputable def sampledWindow (p y h S H U : PTm n) (e : Fin n → ℕ) (g : ℝ → ℂ) : ℂ :=
  let s := termValue S e
  let u := termValue U e
  ∑ i ∈ Finset.range (2*u), readGaussian (rowWeight p y h S H (num (s*termValue H e-u+i))) e *
    g (windowNode s u i)

/-- The full mesh ordinate agrees with the window coordinate at its shifted index. -/
theorem ordinate_windowNode (S H U i : ℕ) (hS : 0 < S) (hU : U ≤ S*H) :
    ordinate S H (S*H-U+i) = windowNode S U i := by
  have s₀ : (S : ℝ) ≠ 0 := by positivity
  rw [ordinate,windowNode,Nat.cast_add,Nat.cast_sub hU,Nat.cast_mul]
  field_simp
  ring

/-- On the exact mesh from `−U/S` to `U/S`, compose the analytic left-endpoint
mesh error with the independent error of the actual kernel program. The
amplitude bound is for the factor multiplying the kernel. -/
theorem sampled_window_error (p y h S H U : PTm n) (e : Fin n → ℕ) (g : ℝ → ℂ) (B L : ℝ)
    (hy : 0 < termValue y e) (hh : 0 < termValue h e) (hS : 0 < termValue S e)
    (hU : termValue U e ≤ termValue S e*termValue H e) (hL₀ : 0 ≤ L) :
    let s := termValue S e
    let u := termValue U e
    let T := (u : ℝ)/s
    let Y := termValue y e+termValue h e
    let F := fun t => Complex.I*smoothingKernel (termValue y e) Y (termValue h e) (eulerPoint t)*g t
    (∀ t ∈ Icc (-T) T, ∀ v ∈ Icc (-T) T, ‖F t-F v‖ ≤ L*|t-v|) →
    (∀ t ∈ Icc (-T) T, ‖g t‖ ≤ B) →
    ‖(∫ t in -T..T, F t) - sampledWindow p y h S H U e g‖ ≤
      (2*(u : ℝ))*(L/(s : ℝ)^2+
        B*((Y : ℝ)^3+(termValue y e : ℝ)^3)/
          (6*(termValue h e : ℝ)*s*(2 : ℝ)^(termValue p e))) := by
  intro s u T Y F hLip hBound
  let δ : ℝ := 1/s
  let E : ℝ := ((Y : ℝ)^3+(termValue y e : ℝ)^3)/
    (6*(termValue h e : ℝ)*s*(2 : ℝ)^(termValue p e))
  have hδ : 0 ≤ δ := by positivity
  have window_end : -T+((2*u : ℕ) : ℝ)*δ = T := by
    simp only [T,δ,Nat.cast_mul,Nat.cast_ofNat]
    ring
  have mesh (i : ℕ) : -T+(i : ℝ)*δ = windowNode s u i := by
    simp only [windowNode,T,δ]
    ring
  let K := fun t => Complex.I*smoothingKernel (termValue y e) Y (termValue h e) (eulerPoint t)
  let weight := fun i => readGaussian (rowWeight p y h S H (num (s*termValue H e-u+i))) e
  have row (i : ℕ) (_ : i < 2*u) : ‖(δ : ℂ)*K (windowNode s u i)-weight i‖ ≤ E := by
    have sample := row_weight_error p y h S H (num (s*termValue H e-u+i)) e hy hh hS
    simp only [eval_numeral] at sample
    rw [ordinate_windowNode s (termValue H e) u i hS hU] at sample
    dsimp only [K]
    rw [← _root_.mul_assoc, show (δ : ℂ)*Complex.I = Complex.I/(s : ℂ) by
      simp only [δ,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_natCast]; ring]
    exact sample
  exact (sampled_error K g weight (windowNode s u) hδ window_end mesh hL₀ hLip hBound row).trans_eq
    (by dsimp only [E,δ]; push_cast; ring)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedRightContourQuadrature
