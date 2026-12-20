import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Horizontal.RetainedHorizontalContourPoleQuadrature
import IPRADerivations.AnalyticNumberTheory.GRH.Euler.RightLine.RetainedRightContourEulerComparison
import IPRADerivations.AnalyticNumberTheory.Perron.DirichletHorizontalComparison

/-! # Horizontal comparison for the retained roots and matched character -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedHorizontalContourEulerComparison

open Set
open OneSidedSplitPolynomial (splitPolynomial)
open RetainedHorizontalContourPoleQuadrature (kernelCap)
open QuarticTaylorApproximation (anchor innerRadius)
open QuarticSplitLogDerivative (derivativeCap)

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open StandardGaussian (readGaussian)
open GeneratedExponentTables (block)
open NonprincipalExponentCoefficient (TableMatches)
open NonprincipalExponentTaylorSplit (roots leading)
open NonprincipalExponentTaylorDiskError (reportPolynomial_error)
open RetainedRightContourEulerComparison (reportPolynomial_translated)

variable {n : ℕ}

private theorem retained_split_disk_error (q ordinal J k : PTm n) (e : Fin n → ℕ)
    [NeZero (termValue q e)] (χ : DirichletCharacter ℂ (termValue q e)) (hχ : χ ≠ 1)
    (hrows : let T := entry (block q) ordinal
      0 < termValue (fstT T) e ∧ TableMatches (sndT T) q (fstT T) e χ)
    (hk : 2 ≤ termValue k e) :
    let T := entry (block q) ordinal
    let R := roots (sndT T) q (fstT T) J k
    let s := Finset.range (termValue (length R) e)
    let α := fun i => readGaussian (entry R (num i)) e+(anchor (termValue J e) : ℂ)
    let lead := readGaussian (leading (sndT T) q (fstT T) J k) e
    ∀ z, ‖z-(anchor (termValue J e) : ℂ)‖ ≤ innerRadius (termValue J e) →
      ‖(splitPolynomial s α lead).eval z-χ.LFunction z‖ ≤ (1/2 : ℝ)^(termValue k e) := by
  intro T R s α lead z hz
  rw [← reportPolynomial_translated (sndT T) q (fstT T) J k e]
  exact reportPolynomial_error (sndT T) q (fstT T) J k e χ hχ hrows.1 hrows.2 hk hz

/-- The matched retained character and its exact returned roots on the
selected horizontal segment with a supplied analytic margin. -/
theorem retained_horizontal_comparison_of_margin (q ordinal J k : PTm n) (e : Fin n → ℕ)
    [NeZero (termValue q e)] (χ : DirichletCharacter ℂ (termValue q e)) (hχ : χ ≠ 1)
    (hrows : let T := entry (block q) ordinal
      0 < termValue (fstT T) e ∧ TableMatches (sndT T) q (fstT T) e χ)
    (hk : 2 ≤ termValue k e) (y h : ℕ) (hy : 0 < y) (hh : 0 < h)
    (c t μ : ℝ) (hc₀ : 1/32 ≤ c) (hc₂ : c ≤ 2) (ht₀ : t ≠ 0)
    (htJ : |t| ≤ (termValue J e : ℝ)+8)
    (hμ : 0 < μ) (hsmall : (1/2 : ℝ)^(termValue k e) ≤ μ/2)
    (hF : ∀ x ∈ Icc c 2, μ ≤ ‖χ.LFunction ⟨x,t⟩‖) :
    let T := entry (block q) ordinal
    let R := roots (sndT T) q (fstT T) J k
    let s := Finset.range (termValue (length R) e)
    let α := fun i => readGaussian (entry R (num i)) e+(anchor (termValue J e) : ℂ)
    let ε := (1/2 : ℝ)^(termValue k e)
    ‖horizontalIntegral y h c t (horizontalPoles s α t)-
      horizontalIntegral y h c t (horizontalLogDerivative χ t)‖ ≤
      (2-c)*kernelCap y h t*(512*ε/μ+2*(derivativeCap (termValue q e) (termValue J e) : ℝ)*ε/μ^2) := by
  intro T R s α
  exact horizontal_comparison_of_analytic_margin χ hχ (termValue J e) y h s α
    (readGaussian (leading (sndT T) q (fstT T) J k) e) hy hh c t μ _ hc₀ hc₂ ht₀ htJ
    hμ hsmall hF (retained_split_disk_error q ordinal J k e χ hχ hrows hk)

-- The constructor-name linter exceeds its recursion limit while reducing the payment bound.
set_option linter.constructorNameAsVariable false in
/-- Clearance of the actual returned root list supplies an analytic
margin after payment by the exact scheduled Taylor disk precision. -/
theorem retained_horizontal_comparison_of_clearance_payment (q ordinal J k : PTm n) (e : Fin n → ℕ)
    [NeZero (termValue q e)] (χ : DirichletCharacter ℂ (termValue q e)) (hχ : χ ≠ 1)
    (hrows : let T := entry (block q) ordinal
      0 < termValue (fstT T) e ∧ TableMatches (sndT T) q (fstT T) e χ)
    (hk : 2 ≤ termValue k e) (y h : ℕ) (hy : 0 < y) (hh : 0 < h)
    (c t η : ℝ) (hc₀ : 1/32 ≤ c) (hc₂ : c ≤ 2) (ht₀ : t ≠ 0)
    (htJ : |t| ≤ (termValue J e : ℝ)+8) (hη : 0 < η)
    (hsep : let T := entry (block q) ordinal
      let R := roots (sndT T) q (fstT T) J k
      ∀ i < termValue (length R) e, η ≤ |t-(readGaussian (entry R (num i)) e).im|)
    (hpay : let T := entry (block q) ordinal
      let R := roots (sndT T) q (fstT T) J k
      (1/2 : ℝ)^(termValue k e) <
        ‖readGaussian (leading (sndT T) q (fstT T) J k) e‖*η^(termValue (length R) e)) :
    let T := entry (block q) ordinal
    let R := roots (sndT T) q (fstT T) J k
    let s := Finset.range (termValue (length R) e)
    let α := fun i => readGaussian (entry R (num i)) e+(anchor (termValue J e) : ℂ)
    let lead := readGaussian (leading (sndT T) q (fstT T) J k) e
    let ε := (1/2 : ℝ)^(termValue k e)
    let μ := ‖lead‖*η^(termValue (length R) e)-ε
    ‖horizontalIntegral y h c t (horizontalPoles s α t)-
      horizontalIntegral y h c t (horizontalLogDerivative χ t)‖ ≤
      (2-c)*kernelCap y h t*(512*ε/μ+2*(derivativeCap (termValue q e) (termValue J e) : ℝ)*ε/μ^2) := by
  intro T R s α lead ε
  have card : s.card = termValue (length R) e := Finset.card_range _
  have sep : ∀ i ∈ s, η ≤ |t-(α i).im| := fun i hi => by
    simpa only [α,Complex.add_im,Complex.natCast_im,_root_.add_zero] using hsep i (Finset.mem_range.1 hi)
  have approx : ∀ z, ‖z-(anchor (termValue J e) : ℂ)‖ ≤ innerRadius (termValue J e) →
      ‖(splitPolynomial s α lead).eval z-χ.LFunction z‖ ≤ ε :=
    retained_split_disk_error q ordinal J k e χ hχ hrows hk
  change ε < ‖lead‖*η^(termValue (length R) e) at hpay
  clear_value s α lead
  rw [← card] at hpay ⊢
  exact horizontal_comparison_of_clearance_payment χ hχ (termValue J e) y h s α lead
    hy hh c t η ε hc₀ hc₂ ht₀ htJ hη sep (by positivity) hpay approx

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedHorizontalContourEulerComparison
