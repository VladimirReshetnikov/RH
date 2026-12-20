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
open DirichletCharacter
open StandardGaussianFiniteFolds (eval_numeral)
open ComplexQuarticBoxCover (InBox)
open PrincipalRightBoxGrid (denominator first vertex)
open PrincipalRightRationalGrid (GridCertified principal_box_margin samplingPrecision sampling_payment)
open PrincipalRightGridFormula (vertexGuard_iff)
open PrincipalTaylorComputedApproximation (computedApproximant_error)

export PrincipalRightBoxGrid (mesh_pos vertex_in_box)

/-- An explicit uniform margin pays every literal principal vertex check
at the given rational resolution. -/
theorem gridCertified_of_margin (q J L H D : ℕ) [NeZero q] (hL : 0 < L) (hD : 0 < D)
    (hHJ : H ≤ J+8) (hmargin : ∀ z, InBox L H z → 2/(D : ℝ) ≤ ‖LFunctionTrivChar₁ q z‖) :
    GridCertified q J L H D := by
  let S := denominator q L H D
  let k := samplingPrecision D
  have hq : 0 < q := NeZero.pos q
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
      ∀ z, InBox L H z → LFunctionTrivChar₁ q z ≠ 0 :=
  exists_certificate_iff_zero_free (GridCertified q J L H)
    (differentiable_LFunctionTrivChar₁ q).continuous
    (fun D hD hc _ hz => principal_box_margin q J L H D hL hD hHJ hc hz)
    (fun D hD => gridCertified_of_margin q J L H D hL hD hHJ)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalRightGridCompleteness
