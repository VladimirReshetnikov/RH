import IPRADerivations.AnalyticNumberTheory.Zeta.DirichletTaylorBounds
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quartic.QuarticApproximantDiskBounds

/-!
# Explicit finite Taylor approximation of the actual quartic L-function

Use the report's anchor and two radii. A single Gaussian-rational shifted
polynomial pays the specified value error throughout the rectangle and all
the original left-contour disks.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.QuarticTaylorApproximation

open FiniteCauchyApproximation GaussianTaylorGrid
open QuarticCharacterReading (character)
open ComplexQuarticTableReading (character_ne_principal)
open Metric Polynomial Set

/-- Taylor polynomial after Gaussian-rational rounding in the shifted basis. -/
noncomputable def approximant (m : ℕ) (hm : Nat.Prime (4*m+1)) (J k : ℕ) : Polynomial ℂ :=
  let q := 4*m+1
  shifted (snap (denominator q J k) ∘ coefficient (character m hm).LFunction
    (anchor J : ℂ) (outerRadius J)) (anchor J : ℂ) (terms q J k)

theorem approximant_degree_le (m J k : ℕ) (hm : Nat.Prime (4*m+1)) :
    (approximant m hm J k).natDegree ≤ terms (4*m+1) J k :=
  shifted_degree_le _ _ _

/-- The original quartic bound is the nonprincipal coefficient bound
at the quartic character. -/
theorem cauchy_coefficient_norm_le (m J : ℕ) (hm : Nat.Prime (4*m+1)) (j : ℕ) :
    ‖coefficient (character m hm).LFunction (anchor J : ℂ) (outerRadius J) j‖ ≤
      (magnitude (4*m+1) J : ℝ) := by
  let : NeZero (4*m+1) := ⟨hm.ne_zero⟩
  exact nonprincipal_cauchy_coefficient_norm_le (character m hm) (character_ne_principal m hm) J j

/-- The original quartic truncation estimate. -/
theorem unrounded_approximant_error (m J k : ℕ) (hm : Nat.Prime (4*m+1)) {z : ℂ}
    (hz : ‖z-(anchor J : ℂ)‖ ≤ innerRadius J) :
    ‖(character m hm).LFunction z-
      (shifted (coefficient (character m hm).LFunction (anchor J : ℂ) (outerRadius J))
        (anchor J : ℂ) (terms (4*m+1) J k)).eval z‖ ≤ (1/2 : ℝ)^k/2 := by
  let : NeZero (4*m+1) := ⟨hm.ne_zero⟩
  exact nonprincipal_unrounded_approximant_error (character m hm) (character_ne_principal m hm) J k hz

/-- Uniform value approximation on the entire inner disk at precision (2^{-k}). -/
theorem approximant_error (m J k : ℕ) (hm : Nat.Prime (4*m+1)) {z : ℂ}
    (hz : ‖z-(anchor J : ℂ)‖ ≤ innerRadius J) :
    ‖(approximant m hm J k).eval z-(character m hm).LFunction z‖ ≤ (1/2 : ℝ)^k := by
  let : NeZero (4*m+1) := ⟨hm.ne_zero⟩
  have hχ := character_ne_principal m hm
  exact rounded_error (4*m+1) J k (DirichletCharacter.differentiable_LFunction hχ).differentiableOn
    (fun _ hw => norm_on_outer_disk (character m hm) hχ J hw) hz

/-- Each original disk uses the same polynomial and degree budget. -/
theorem left_disk_approximation (m J k : ℕ) (hm : Nat.Prime (4*m+1)) {c z : ℂ}
    (hc : c.re = 2) (hc' : |c.im| ≤ (J : ℝ)+1/2) (hz : z ∈ closedBall c (63/32)) :
    ‖(approximant m hm J k).eval z-(character m hm).LFunction z‖ ≤ (1/2 : ℝ)^k :=
  approximant_error m J k hm (left_disk_mem_inner_disk J hc hc' hz)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.QuarticTaylorApproximation
