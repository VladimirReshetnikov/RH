import IPRADerivations.AnalyticNumberTheory.Zeta.DirichletTaylorComparison
import IPRADerivations.AnalyticNumberTheory.Zeta.PrincipalRightBoxGrid

/-!
# A common right-hand mesh for nonprincipal Dirichlet characters

The principal derivative bound dominates the nonprincipal one, so the
same mesh transfers vertex tests to a uniform lower bound in both cases.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.QuadraticRightBoxGrid

open ComplexQuarticBoxCover (InBox)
open PrincipalRightBoxGrid (denominator first vertex norm_box_change_of_deriv_le
  mesh_payment_of_cap_le box_margin_of_vertices)

theorem norm_box_change {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    (L H : ℕ) {z w : ℂ} (hz : InBox L H z) (hw : InBox L H w) :
    ‖χ.LFunction z-χ.LFunction w‖ ≤ (QuarticSplitLogDerivative.derivativeCap q H : ℝ)*‖z-w‖ :=
  norm_box_change_of_deriv_le (DirichletCharacter.differentiable_LFunction hχ)
    (fun x => QuarticSplitLogDerivative.norm_nonprincipal_derivative_le χ hχ H (z := x)) hz hw

theorem mesh_payment (q L H D : ℕ) (hq : 0 < q) (hL : 0 < L) (hD : 0 < D) :
    (QuarticSplitLogDerivative.derivativeCap q H : ℝ)*(2/(denominator q L H D : ℝ))
      ≤ 1/(4*(D : ℝ)) := by
  apply mesh_payment_of_cap_le q L H D _ hq hL hD
  unfold QuarticSplitLogDerivative.derivativeCap PrincipalApproximantBounds.derivativeCap
  push_cast
  have hs : (256 : ℝ)*(1+128*((H : ℝ)+14)) ≤ 2^18*((H : ℝ)+14)^2 := by
    norm_num
    nlinarith only [sq_nonneg (H : ℝ), Nat.cast_nonneg (α := ℝ) H]
  nlinarith only [mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α := ℝ) q)]

/-- Margins for any approximant at the active vertices give a lower bound
on the whole box for the corresponding nonprincipal Dirichlet function. -/
theorem nonprincipal_box_margin_of_vertices {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (L H D : ℕ) (hL : 0 < L) (hD : 0 < D)
    (V : ℂ → ℂ) (heval : ∀ w, InBox L H w → ‖V w-χ.LFunction w‖ ≤ 1/(4*(D : ℝ)))
    (hc : let S := denominator q L H D
      ∀ i : Fin (4*S+1), ∀ j : Fin (2*H*S+1), first q L H D ≤ i.val →
        1/(D : ℝ) ≤ ‖V (vertex S H i.val j.val)‖) {z : ℂ} (hz : InBox L H z) :
    1/(2*(D : ℝ)) ≤ ‖χ.LFunction z‖ :=
  box_margin_of_vertices q L H D hL hD χ.LFunction V heval
    (fun _ _ hz hw hdist =>
      (norm_box_change χ hχ L H hz hw).trans
        ((mul_le_mul_of_nonneg_left hdist (Nat.cast_nonneg _)).trans
          (mesh_payment q L H D (NeZero.pos q) hL hD)))
    hc hz

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.QuadraticRightBoxGrid
