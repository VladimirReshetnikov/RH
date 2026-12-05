import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quartic.Taylor.QuarticTaylorSmoothedBound
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quartic.Taylor.QuarticTaylorResidueBound

/-!
# The one-sided prime-power estimate for the scheduled quartic factor

Read the actual compiled precision and original scale terms. From a
supplied certified right grid, the selected rational contour proves
the unsmoothed bound for the nonprincipal quartic character.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.QuarticOneSidedPrimeBound

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open StandardGaussian (readGaussian)
open StandardGaussianFiniteFolds (eval_numeral)
open QuarticTaylorDiskProgram (reportRoots leading)
open QuarticTaylorRightScan (precision)
open QuarticTaylorRightContour (read_precision)
open QuarticTaylorSmoothedBound (report_smoothed_average_bound)
open QuarticTaylorResidueBins (reported_bin_count)
open QuarticTaylorResidueBound (report_height_guard nonprincipal_primePower_bound_of_selected)
open QuarticCharacterReading (character)
open ComplexQuarticBoxCover (GridCertified)
open OneSidedRightEdgeError (rightErrorStage)
open OneSidedReportScale (reportL reportH reportJ)

variable {n : ℕ}

/-- The original 6500 square-root bound for the literal quartic witness
at either cutoff, conditional on the finite certified grid. -/
theorem report_primePower_bound
    (m J L rightHeight D Y : PTm n) (e : Fin n → ℕ) (n₀ y : ℕ)
    (hn : 100 ≤ n₀) (hy : y = n₀ ∨ y = 2*n₀)
    (hm : Nat.Prime (4*termValue m e+1)) (hq : 4*termValue m e+1 ≤ n₀)
    (hJ : termValue J e = reportJ (4*termValue m e+1) y)
    (hL : termValue L e = reportL n₀) (hR : termValue rightHeight e = termValue J e+8)
    (hD : 0 < termValue D e) (hY : termValue Y e = y+reportH y)
    {stages radii}
    (hc : GridCertified (termValue m e) (termValue L e) (termValue rightHeight e)
      (termValue D e) stages radii) :
    ‖∑ r ∈ Finset.range (y+1), (character (termValue m e) hm) r *
      (ArithmeticFunction.vonMangoldt r : ℝ)‖ ≤ 6500*Real.sqrt y*(termValue L e : ℝ)^2 := by
  let H := reportH y
  let q := 4*termValue m e+1
  let s := rightErrorStage J Y
  let k := precision m J D s
  let R := reportRoots m J k
  let ids := Finset.range (termValue (length R) e)
  let α := fun i => readGaussian (entry R (num i)) e
  let lead := readGaussian (leading m J k) e
  have hL₀ : 0 < termValue L e := by rw [hL]; unfold reportL; omega
  have hJ₁ : 1 ≤ termValue J e := by rw [hJ]; unfold reportJ; omega
  have hRT : termValue J e+1 ≤ termValue rightHeight e := by rw [hR]; omega
  have hH₁ : 1 ≤ H := by
    have hH10 := (OneSidedReportScale.report_scale_guards n₀ q y hn hm.pos hq hy).2.1
    omega
  have hheight := report_height_guard hY hJ
  have hselected := report_smoothed_average_bound m J L rightHeight D Y e y H (by omega) hH₁ hY
    hm hL₀ hD hJ₁ hRT hR.le hheight hc
  have hk : 3 ≤ termValue k e := by
    change 3 ≤ termValue (precision m J D s) e
    rw [read_precision, QuarticSplitLogDerivative.comparisonPrecision]
    omega
  exact nonprincipal_primePower_bound_of_selected (character (termValue m e) hm) ids α lead
    n₀ y (termValue L e) (termValue J e) (termValue Y e) hn hy hm.pos hq hL hY
    (reported_bin_count m J k e hm hk) hselected

private theorem transport_grid {m m' L L' H H' D D' : ℕ}
    (hm : m' = m) (hL : L' = L) (hH : H' = H) (hD : D' = D)
    (h : ∃ a b, GridCertified m L H D a b) :
    ∃ a b, GridCertified m' L' H' D' a b := by
  subst m'
  subst L'
  subst H'
  subst D'
  exact h

private theorem transport_primePower_bound {m m' L L' y : ℕ} (hm : m' = m) (hL : L' = L)
    {hp : Nat.Prime (4*m+1)} {hp' : Nat.Prime (4*m'+1)}
    (h : ‖∑ r ∈ Finset.range (y+1), (character m' hp') r *
      (ArithmeticFunction.vonMangoldt r : ℝ)‖ ≤ 6500*Real.sqrt y*(L' : ℝ)^2) :
    ‖∑ r ∈ Finset.range (y+1), (character m hp) r *
      (ArithmeticFunction.vonMangoldt r : ℝ)‖ ≤ 6500*Real.sqrt y*(L : ℝ)^2 := by
  subst m'
  subst L'
  exact h

/-- Standard-model endpoint at either cutoff. The input grid is at
the exact report height, and the polynomial is the scheduled split
applied to numeral codes for those parameters. -/
theorem quartic_primePower_bound
    (m n₀ y D : ℕ) (hn : 100 ≤ n₀) (hy : y = n₀ ∨ y = 2*n₀)
    (hm : Nat.Prime (4*m+1)) (hq : 4*m+1 ≤ n₀) (hD : 0 < D)
    {stages radii}
    (hc : GridCertified m (reportL n₀) (reportJ (4*m+1) y+8) D stages radii) :
    ‖∑ r ∈ Finset.range (y+1), (character m hm) r*(ArithmeticFunction.vonMangoldt r : ℝ)‖ ≤
      6500*Real.sqrt y*(reportL n₀ : ℝ)^2 := by
  let e : Fin 0 → ℕ := Fin.elim0
  let mT : PTm 0 := num m
  let JT : PTm 0 := num (reportJ (4*m+1) y)
  let LT : PTm 0 := num (reportL n₀)
  let RT : PTm 0 := num (reportJ (4*m+1) y+8)
  let DT : PTm 0 := num D
  let YT : PTm 0 := num (y+reportH y)
  have hm' : Nat.Prime (4*termValue mT e+1) := by simpa only [mT,eval_numeral] using hm
  have hq' : 4*termValue mT e+1 ≤ n₀ := by simpa only [mT,eval_numeral] using hq
  have hJ' : termValue JT e = reportJ (4*termValue mT e+1) y := by
    simp only [JT,mT,eval_numeral]
  have hL' : termValue LT e = reportL n₀ := eval_numeral _ _
  have hR' : termValue RT e = termValue JT e+8 := by simp only [RT,JT,eval_numeral]
  have hD' : 0 < termValue DT e := by simpa only [DT,eval_numeral] using hD
  have hY' : termValue YT e = y+reportH y := eval_numeral _ _
  have hmR : termValue mT e = m := eval_numeral _ _
  have hRR : termValue RT e = reportJ (4*m+1) y+8 := eval_numeral _ _
  have hDR : termValue DT e = D := eval_numeral _ _
  have hGrid : ∃ a b, GridCertified (termValue mT e) (termValue LT e)
      (termValue RT e) (termValue DT e) a b :=
    transport_grid hmR hL' hRR hDR ⟨stages,radii,hc⟩
  obtain ⟨a,b,hab⟩ := hGrid
  have ht := report_primePower_bound mT JT LT RT DT YT e n₀ y hn hy hm' hq' hJ' hL' hR' hD' hY' hab
  exact transport_primePower_bound hmR hL' ht

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.QuarticOneSidedPrimeBound
