import IPRADerivations.Analysis.Complex.TaylorRectangle
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.RightLine.PrincipalRightGridFormula

/-!
# Standard-model existence of principal mesh certificates

On a fixed closed report box, nonvanishing supplies a positive
minimum. A sufficiently small mesh tolerance then yields a passing
finite rational certificate for the actual principal coefficient program.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalRightGridCompleteness

open_ipra
open Complex DirichletCharacter Metric Set Polynomial
open StandardGaussianFiniteFolds (eval_numeral)
open ComplexQuarticBoxCover (InBox left)
open PrincipalApproximantBounds (derivativeCap)
open PrincipalRightBoxGrid (denominator meshBase first vertex)
open PrincipalRightRationalGrid (GridCertified principal_box_margin samplingPrecision sampling_payment)
open PrincipalRightGridFormula (vertexGuard_iff)
open PrincipalTaylorComputedApproximation (computedApproximant_error)

theorem mesh_pos (q L H D : ℕ) (hq : 0 < q) (hL : 0 < L) (hD : 0 < D) :
    0 < denominator q L H D := by unfold denominator meshBase derivativeCap; positivity

/-- All active rational vertices are inside that same closed report box. -/
theorem vertex_in_box (q L H D : ℕ) (hq : 0 < q) (hL : 0 < L) (hD : 0 < D)
    {i j : ℕ} (hfirst : first q L H D ≤ i) (hi : i ≤ 4*denominator q L H D)
    (hj : j ≤ 2*H*denominator q L H D) : InBox L H (vertex (denominator q L H D) H i j) := by
  let S := denominator q L H D
  have hS : 0 < (S : ℝ) := Nat.cast_pos.2 (mesh_pos q L H D hq hL hD)
  have hleft : (S : ℝ)*left L = (first q L H D : ℝ) := by
    unfold S denominator first left
    push_cast
    have hL' : (L : ℝ) ≠ 0 := by exact_mod_cast hL.ne'
    field_simp
    ring
  have hfirst' : (first q L H D : ℝ) ≤ i := by exact_mod_cast hfirst
  have hi' : (i : ℝ) ≤ 4*(S : ℝ) := by exact_mod_cast hi
  have hj' : (j : ℝ) ≤ 2*(H : ℝ)*(S : ℝ) := by exact_mod_cast hj
  refine ⟨?_,?_,abs_le.2 ⟨?_,?_⟩⟩
  · change left L ≤ (i : ℝ)/S
    apply (le_div_iff₀ hS).2
    rwa [_root_.mul_comm, hleft]
  · change (i : ℝ)/S ≤ 4
    exact (div_le_iff₀ hS).2 hi'
  · change -(H : ℝ) ≤ (j : ℝ)/S-H
    linarith only [show 0 ≤ (j : ℝ)/S by positivity]
  · change (j : ℝ)/S-(H : ℝ) ≤ H
    have h := (div_le_iff₀ hS).2 hj'
    linarith only [h]

/-- An explicit uniform margin pays every literal principal vertex check
at the given rational resolution. -/
theorem gridCertified_of_margin (q J L H D : ℕ) [NeZero q] (hL : 0 < L) (hD : 0 < D)
    (hHJ : H ≤ J+8) (hmargin : ∀ z, InBox L H z → 2/(D : ℝ) ≤ ‖LFunctionTrivChar₁ q z‖) :
    GridCertified q J L H D := by
  let S := denominator q L H D
  let k := samplingPrecision D
  have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hS : 0 < S := mesh_pos q L H D hq hL hD
  change ∀ i : Fin (4*S+1), ∀ j : Fin (2*H*S+1), first q L H D ≤ i.val → _
  intro i j hi
  have hw := vertex_in_box q L H D hq hL hD hi (Nat.le_of_lt_succ i.isLt) (Nat.le_of_lt_succ j.isLt)
  let w := vertex S H i.val j.val
  have he := (computedApproximant_error q J k (hw.mem_inner_disk hHJ)).trans (sampling_payment D hD)
  have hpay := vertex_margin_of_approx (hmargin w hw) he
  let e : Fin 0 → ℕ := Fin.elim0
  apply (vertexGuard_iff (num q) (num J) (num k) (num D) (num S) (num H) (num i.val) (num j.val) e
    (by rwa [eval_numeral]) (by rwa [eval_numeral])).2
  simpa only [eval_numeral] using hpay

/-- On a fixed closed box the standard-model certificate exists exactly
when the actual regularized principal function is nonvanishing. -/
theorem exists_gridCertified_iff_zero_free (q J L H : ℕ) [NeZero q] (hL : 0 < L) (hHJ : H ≤ J+8) :
    (∃ D : ℕ, 0 < D ∧ GridCertified q J L H D) ↔
      ∀ z, InBox L H z → LFunctionTrivChar₁ q z ≠ 0 := by
  constructor
  · rintro ⟨D,hD,hc⟩ z hz he
    have h := principal_box_margin q J L H D hL hD hHJ hc hz
    rw [he,norm_zero] at h
    have hD' : 0 < (D : ℝ) := Nat.cast_pos.2 hD
    exact (not_le_of_gt (by positivity : (0 : ℝ) < 1/(2*(D : ℝ)))) h
  · intro h
    obtain ⟨D,hD,hm⟩ := exists_resolution_of_zero_free L H hL (LFunctionTrivChar₁ q)
      (differentiable_LFunctionTrivChar₁ q).continuous h
    exact ⟨D,hD,gridCertified_of_margin q J L H D hL hD hHJ hm⟩

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalRightGridCompleteness
