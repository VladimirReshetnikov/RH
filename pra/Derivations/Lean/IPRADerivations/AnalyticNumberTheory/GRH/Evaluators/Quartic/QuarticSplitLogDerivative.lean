import IPRADerivations.AnalyticNumberTheory.Zeta.DirichletTaylorComparison
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quartic.QuarticSplitDerivatives
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quartic.ComplexQuarticBoxCover

/-!
# Quantitative logarithmic derivative comparison

A lower margin for a nonprincipal Dirichlet function and a value error below
half that margin control the logarithmic derivative of the same split
polynomial throughout the right-hand box.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.QuarticSplitLogDerivative

open Polynomial QuarticTaylorApproximation QuarticSplitDerivatives QuarticTaylorSplit
open GaussianTaylorGrid OneSidedSplitPolynomial
open QuarticCharacterReading (character)
open ComplexQuarticTableReading (character_ne_principal)

export LeanProofs.IPRA.Analysis.ComplexEstimates (norm_quotient_difference_le)

theorem norm_derivative_le (m J : ℕ) (hm : Nat.Prime (4*m+1)) {z : ℂ}
    (hleft : 1/32 ≤ z.re) (hright : z.re ≤ 4) (hheight : |z.im| ≤ (J : ℝ)+8) :
    ‖deriv (character m hm).LFunction z‖ ≤ (derivativeCap (4*m+1) J : ℝ) :=
  norm_nonprincipal_derivative_le (character m hm) (character_ne_principal m hm)
    J hleft hright hheight

/-- A single value-error bound controls the logarithmic derivative on
the contour wherever the actual quartic function has a positive margin. -/
theorem log_derivative_error_of_disk_approximation (m J : ℕ)
    (hm : Nat.Prime (4*m+1)) (P : Polynomial ℂ) {μ ε : ℝ}
    (hμ : 0 < μ) (hsmall : ε ≤ μ/2)
    (happrox : ∀ z, ‖z-(anchor J : ℂ)‖ ≤ innerRadius J →
      ‖P.eval z-(character m hm).LFunction z‖ ≤ ε)
    {z : ℂ} (hleft : 1/32 ≤ z.re) (hright : z.re ≤ 4)
    (hheight : |z.im| ≤ (J : ℝ)+8)
    (hlo : μ ≤ ‖(character m hm).LFunction z‖) :
    μ/2 ≤ ‖P.eval z‖ ∧
      ‖P.derivative.eval z/P.eval z-deriv (character m hm).LFunction z/
        (character m hm).LFunction z‖ ≤
      512*ε/μ+2*(derivativeCap (4*m+1) J : ℝ)*ε/μ^2 :=
  log_derivative_error_of_nonprincipal_disk_approximation (character m hm)
    (character_ne_principal m hm) J P hμ hsmall happrox hleft hright hheight hlo

/-- The actual finite grid certificate supplies the right-hand margin.
The same split polynomial has no roots in that box and admits an explicit
logarithmic derivative comparison there. -/
theorem log_derivative_error_of_certified_box (m J L H D : ℕ)
    (hm : Nat.Prime (4*m+1)) (hL : 0 < L) (hD : 0 < D) (hHJ : H ≤ J+8)
    {stages radii} (hc : ComplexQuarticBoxCover.GridCertified m L H D stages radii)
    (P : Polynomial ℂ) {ε : ℝ} (hε : ε ≤ 1/(4*(D : ℝ)))
    (happrox : ∀ z, ‖z-(anchor J : ℂ)‖ ≤ innerRadius J →
      ‖P.eval z-(character m hm).LFunction z‖ ≤ ε)
    {z : ℂ} (hz : ComplexQuarticBoxCover.InBox L H z) :
    1/(4*(D : ℝ)) ≤ ‖P.eval z‖ ∧
      ‖P.derivative.eval z/P.eval z-deriv (character m hm).LFunction z/
        (character m hm).LFunction z‖ ≤
      (1024*(D : ℝ)+8*(D : ℝ)^2*(derivativeCap (4*m+1) J : ℝ))*ε :=
  log_derivative_error_of_nonprincipal_box (character m hm) (character_ne_principal m hm)
    hD hHJ P hε happrox hz (ComplexQuarticBoxCover.LFunction_box_margin m L H D hm hL hD hc hz).1

/-- A bounded split Gaussian-rational polynomial simultaneously supplies
the original left-side value error and right-side comparison at precision
(2^{-k}), whenever the actual finite grid certificate passes. -/
theorem exists_split_for_certified_box (m J L H D k : ℕ)
    (hm : Nat.Prime (4*m+1)) (hL : 0 < L) (hD : 0 < D) (hHJ : H ≤ J+8)
    {stages radii} (hc : ComplexQuarticBoxCover.GridCertified m L H D stages radii) :
    let q := 4*m+1
    let e := comparisonPrecision q J D k
    let D₀ := coefficientDenominator q J e
    let E := splitDenominator q J e
    let R := D₀*magnitude q J+3
    ∃ n : ℕ, ∃ u v : Fin n → ℤ, ∃ u₀ v₀ : ℤ, n ≤ rootCountBound q J e ∧
      (∀ i, |u i| ≤ (E*R : ℕ) ∧ |v i| ≤ (E*R : ℕ)) ∧
      |u₀| ≤ (D₀*magnitude q J : ℕ) ∧ |v₀| ≤ (D₀*magnitude q J : ℕ) ∧
      let P := splitPolynomial Finset.univ (fun i => (anchor J : ℂ)+point E (u i) (v i))
        (point D₀ u₀ v₀)
      (∀ z, ‖z-(anchor J : ℂ)‖ ≤ innerRadius J →
        ‖P.eval z-(character m hm).LFunction z‖ ≤ 1/8) ∧
      ∀ z, ComplexQuarticBoxCover.InBox L H z →
        1/(4*(D : ℝ)) ≤ ‖P.eval z‖ ∧
          ‖P.derivative.eval z/P.eval z-deriv (character m hm).LFunction z/
            (character m hm).LFunction z‖ ≤ (1/2 : ℝ)^k := by
  intro q e
  have h₃ : 3 ≤ e := by unfold e comparisonPrecision; omega
  obtain ⟨n,u,v,u₀,v₀,hn,hroots,hleadRe,hleadIm,herr⟩ :=
    exists_split_approximation m J e hm (by omega)
  refine ⟨n,u,v,u₀,v₀,hn,hroots,hleadRe,hleadIm,?_,?_⟩
  · intro z hz
    exact (herr z hz).trans ((pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1/2)
      (by norm_num) h₃).trans_eq (by norm_num))
  · intro z hz
    have hpay := comparison_payment q J D k hD
    have hc' := log_derivative_error_of_certified_box m J L H D hm hL hD hHJ hc _ hpay.1 herr hz
    refine ⟨hc'.1, hc'.2.trans ?_⟩
    have hpay' := hpay.2
    unfold comparisonCost at hpay'
    push_cast [q] at hpay'
    exact hpay'

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.QuarticSplitLogDerivative
