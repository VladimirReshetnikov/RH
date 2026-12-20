import IPRADerivations.AnalyticNumberTheory.GRH.Perron.Schedule.QuadraticTaylorSmoothedBound
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quartic.Taylor.QuarticTaylorResidueBound

/-!
# The report's one-sided estimate for the literal quadratic character

The original smoothing, signed-bin weights, and unsmoothing bounds
give 6500 times the square-root scale for the actual quadratic split,
conditionally on its finite checked right-box certificate.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.QuadraticOneSidedPrimeBound

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open StandardGaussian (readGaussian)
open StandardGaussianFiniteFolds (eval_numeral)
open QuadraticCharacterReading (character character_ne_principal)
open QuadraticTaylorSplit (reportRoots leading reportPolynomial)
open QuadraticTaylorRightContour (precision read_precision)
open QuadraticTaylorSmoothedBound (report_smoothed_average_bound)
open QuadraticRightBoxGrid (GridCertified)
open QuarticTaylorResidueBins (bin_count_of_disk_inputs)
open QuarticTaylorResidueBound (report_height_guard nonprincipal_primePower_bound_of_selected)
open OneSidedRightEdgeError (rightErrorStage)
open OneSidedReportScale (reportL reportH reportJ)

variable {n : ℕ}

private theorem reported_bin_count (q J k : PTm n) (e : Fin n → ℕ)
    (hq : Nat.Prime (termValue q e)) (hq₂ : termValue q e ≠ 2) (hk : 3 ≤ termValue k e)
    (j : ℕ) (hj : j ≤ termValue J e) (a : ℝ)
    (hheight : |a+1/2| ≤ (j : ℝ)+1/2) (picked : Finset ℕ)
    (hsub : picked ⊆ Finset.range (termValue (length (reportRoots q J k)) e))
    (hbin : ∀ i ∈ picked,
      let z := readGaussian (entry (reportRoots q J k) (num i)) e
      1/4 ≤ z.re ∧ z.re ≤ 2 ∧ a ≤ z.im ∧ z.im ≤ a+1) :
    (picked.card : ℝ) ≤ 14*Real.log (1600*(termValue q e : ℝ)*(j+8)^2) := by
  let : NeZero (termValue q e) := ⟨hq.ne_zero⟩
  let c : ℂ := ⟨2,a+1/2⟩
  have hdisk := NonprincipalApproximantDiskBounds.approximant_disk_inputs
    (character (termValue q e) hq) (character_ne_principal _ hq hq₂) j
    (reportPolynomial q J k e) c rfl hheight
  obtain ⟨hu,hl⟩ := hdisk (fun z hz => by
    have hJ : (j : ℝ) ≤ termValue J e := by exact_mod_cast hj
    have hmem := QuarticTaylorApproximation.left_disk_mem_inner_disk (termValue J e) rfl
      (hheight.trans (add_le_add hJ le_rfl)) hz
    have h := QuadraticTaylorDiskError.reportPolynomial_error q J k e hq hq₂ (by omega) hmem
    exact h.trans ((pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1/2)
      (by norm_num) hk).trans_eq (by norm_num)))
  exact bin_count_of_disk_inputs _ _ _ (termValue q e) j a picked hsub hbin hu hl

/-- The original 6500 square-root bound for the literal quadratic witness
at either cutoff, conditional on the finite certified grid. -/
theorem report_primePower_bound
    (q J L rightHeight D Y : PTm n) (e : Fin n → ℕ) (n₀ y : ℕ)
    (hn : 100 ≤ n₀) (hy : y = n₀ ∨ y = 2*n₀)
    (hq : Nat.Prime (termValue q e)) (hq₂ : termValue q e ≠ 2) (hq₀ : termValue q e ≤ n₀)
    (hJ : termValue J e = reportJ (termValue q e) y)
    (hL : termValue L e = reportL n₀) (hR : termValue rightHeight e = termValue J e+8)
    (hD : 0 < termValue D e) (hY : termValue Y e = y+reportH y)
    (hc : GridCertified (termValue q e) (termValue J e) (termValue L e) (termValue rightHeight e)
      (termValue D e)) :
    ‖∑ r ∈ Finset.range (y+1), (character (termValue q e) hq) r *
      (ArithmeticFunction.vonMangoldt r : ℝ)‖ ≤ 6500*Real.sqrt y*(termValue L e : ℝ)^2 := by
  let H := reportH y
  let modulus := termValue q e
  let s := rightErrorStage J Y
  let k := precision q J D s
  let R := reportRoots q J k
  let ids := Finset.range (termValue (length R) e)
  let α := fun i => readGaussian (entry R (num i)) e
  let lead := readGaussian (leading q J k) e
  have hL₀ : 0 < termValue L e := by rw [hL]; unfold reportL; omega
  have hJ₁ : 1 ≤ termValue J e := by rw [hJ]; unfold reportJ; omega
  have hRT : termValue J e+1 ≤ termValue rightHeight e := by rw [hR]; omega
  have hH₁ : 1 ≤ H := by
    have hH10 := (OneSidedReportScale.report_scale_guards n₀ modulus y hn hq.pos hq₀ hy).2.1
    omega
  have hheight := report_height_guard hY hJ
  have hselected := report_smoothed_average_bound q J L rightHeight D Y e y H (by omega) hH₁ hY
    hq hq₂ hL₀ hD hJ₁ hRT hR.le hheight hc
  have hk : 3 ≤ termValue k e := by
    rw [read_precision, QuarticSplitLogDerivative.comparisonPrecision]
    omega
  exact nonprincipal_primePower_bound_of_selected (character (termValue q e) hq) ids α lead
    n₀ y (termValue L e) (termValue J e) (termValue Y e) hn hy hq.pos hq₀ hL hY
    (reported_bin_count q J k e hq hq₂ hk) hselected

/-- The standard-model bound at either literal cutoff with a supplied
finite quadratic grid certificate. -/
theorem quadratic_primePower_bound
    (q n₀ y D : ℕ) (hn : 100 ≤ n₀) (hy : y = n₀ ∨ y = 2*n₀)
    (hq : Nat.Prime q) (hq₂ : q ≠ 2) (hq₀ : q ≤ n₀) (hD : 0 < D)
    (hc : GridCertified q (reportJ q y) (reportL n₀) (reportJ q y+8) D) :
    ‖∑ r ∈ Finset.range (y+1), (character q hq) r*(ArithmeticFunction.vonMangoldt r : ℝ)‖ ≤
      6500*Real.sqrt y*(reportL n₀ : ℝ)^2 := by
  have bound := report_primePower_bound (num q) (num (reportJ q y))
    (num (reportL n₀)) (num (reportJ q y+8)) (num D) (num (y+reportH y))
    Fin.elim0 n₀ y hn hy
  repeat rw [eval_numeral] at bound
  exact bound hq hq₂ hq₀ rfl rfl rfl hD rfl hc

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.QuadraticOneSidedPrimeBound
