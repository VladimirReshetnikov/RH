import IPRADerivations.AnalyticNumberTheory.GRH.Perron.Averages.NonprincipalSelectedAverage
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quartic.Taylor.QuarticTaylorResidueBound

/-!
# The report's one-sided estimate for an arbitrary nonprincipal character

The original smoothing, signed-bin weights, and unsmoothing bounds
give 6500 times the square-root scale for the presented split at the actual modulus,
conditionally on its finite checked right-box certificate.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.NonprincipalOneSidedPrimeBound

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue)
open DirichletCharacter
open NonprincipalExponentCoefficient (TableMatches)
open NonprincipalExponentRightBox (GridCertified)
open QuadraticTaylorRightContour (precision read_precision)
open NonprincipalSelectedAverage (selected_average)
open OneSidedSplitPolynomial (splitPolynomial)
open QuarticTaylorApproximation (anchor innerRadius)
open QuarticTaylorResidueBins (bin_count_of_disk_inputs)
open QuarticTaylorResidueBound (report_height_guard nonprincipal_primePower_bound_of_selected)
open OneSidedRightEdgeError (rightErrorStage)
open OneSidedReportScale (reportL reportH reportJ)

variable {n : ℕ}

private theorem reported_bin_count (ids : Finset ℕ) (α : ℕ → ℂ) (lead : ℂ)
    (q J : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    (hApprox : ∀ z, ‖z-(anchor J : ℂ)‖ ≤ innerRadius J →
      ‖(splitPolynomial ids α lead).eval z-χ.LFunction z‖ ≤ 1/8)
    (j : ℕ) (hj : j ≤ J) (a : ℝ) (hheight : |a+1/2| ≤ (j : ℝ)+1/2)
    (picked : Finset ℕ) (hsub : picked ⊆ ids)
    (hbin : ∀ i ∈ picked, 1/4 ≤ (α i).re ∧ (α i).re ≤ 2 ∧ a ≤ (α i).im ∧ (α i).im ≤ a+1) :
    (picked.card : ℝ) ≤ 14*Real.log (1600*(q : ℝ)*(j+8)^2) := by
  let c : ℂ := ⟨2,a+1/2⟩
  have hdisk := NonprincipalApproximantDiskBounds.approximant_disk_inputs χ hχ j
    (splitPolynomial ids α lead) c rfl hheight
  obtain ⟨hu,hl⟩ := hdisk (fun z hz => by
    have hJ : (j : ℝ) ≤ J := by exact_mod_cast hj
    exact hApprox z (QuarticTaylorApproximation.left_disk_mem_inner_disk J rfl
      (hheight.trans (_root_.add_le_add hJ le_rfl)) hz))
  exact bin_count_of_disk_inputs _ _ _ q j a picked hsub hbin hu hl

/-- The original 6500 square-root bound for a presented split of an arbitrary nonprincipal character
at either cutoff, conditional on the finite certified grid. -/
theorem report_primePower_bound
    (ids : Finset ℕ) (α : ℕ → ℂ) (lead : ℂ)
    (C q h J L rightHeight D Y : PTm n) (e : Fin n → ℕ) (n₀ y : ℕ)
    [NeZero (termValue q e)] (χ : DirichletCharacter ℂ (termValue q e)) (hχ : χ ≠ 1)
    (hh : 0 < termValue h e) (hrows : TableMatches C q h e χ)
    (hn : 100 ≤ n₀) (hy : y = n₀ ∨ y = 2*n₀)
    (hq₀ : termValue q e ≤ n₀)
    (hJ : termValue J e = reportJ (termValue q e) y)
    (hL : termValue L e = reportL n₀) (hR : termValue rightHeight e = termValue J e+8)
    (hD : 0 < termValue D e) (hY : termValue Y e = y+reportH y)
    (hc : GridCertified C q h J L rightHeight D e)
    (hApprox : ∀ z, ‖z-(anchor (termValue J e) : ℂ)‖ ≤ innerRadius (termValue J e) →
      ‖(splitPolynomial ids α lead).eval z-χ.LFunction z‖ ≤
        (1/2 : ℝ)^(termValue (precision q J D (rightErrorStage J Y)) e)) :
    ‖∑ r ∈ Finset.range (y+1), χ r *
      (ArithmeticFunction.vonMangoldt r : ℝ)‖ ≤ 6500*Real.sqrt y*(termValue L e : ℝ)^2 := by
  let H := reportH y
  let modulus := termValue q e
  have hq : 0 < modulus := Nat.pos_of_ne_zero (NeZero.ne modulus)
  let s := rightErrorStage J Y
  let k := precision q J D s
  have hL₀ : 0 < termValue L e := by rw [hL]; unfold reportL; omega
  have hJ₁ : 1 ≤ termValue J e := by rw [hJ]; unfold reportJ; omega
  have hRT : termValue J e+1 ≤ termValue rightHeight e := by rw [hR]; omega
  have hH₁ : 1 ≤ H := by
    have hH10 := (OneSidedReportScale.report_scale_guards n₀ modulus y hn hq hq₀ hy).2.1
    omega
  have hheight := report_height_guard hY hJ
  have hselected := selected_average ids α lead C q h J L rightHeight D Y e y H χ hχ hh hrows
    (by omega) hH₁ hY hL₀ hD hJ₁ hRT hR.le hheight hc hApprox
  have hk : 3 ≤ termValue k e := by
    change 3 ≤ termValue (precision q J D s) e
    rw [read_precision, QuarticSplitLogDerivative.comparisonPrecision]
    omega
  have hsmallDisk : (1/2 : ℝ)^(termValue k e) ≤ 1/8 :=
    (pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num) hk).trans_eq (by norm_num)
  exact nonprincipal_primePower_bound_of_selected χ ids α lead n₀ y (termValue L e) (termValue J e)
    (termValue Y e) hn hy hq hq₀ hL hY
    (reported_bin_count ids α lead (termValue q e) (termValue J e) χ hχ
      (fun z hz => (hApprox z hz).trans hsmallDisk))
    hselected

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.NonprincipalOneSidedPrimeBound
