import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Nonprincipal.Taylor.NonprincipalExponentRightBox
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quadratic.QuadraticContourInputs
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quadratic.QuadraticTaylorRightContour
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Rectangles.OneSidedSelectedAverage

/-!
# The nonprincipal average on the selected report rectangle

One split polynomial with the scheduled disk error supplies the selected
lines, the comparison on the fourth edge, and the centered principal
prime-power average with the original contour charges.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.NonprincipalSelectedAverage

open_ipra
open Complex DirichletCharacter Metric Set Polynomial
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue)
open scoped BigOperators Interval
open QuarticTaylorApproximation (anchor innerRadius left_disk_mem_inner_disk)
open QuarticTaylorContour (bins bottom weight inBox_two eval_ne_zero_of_lower
  leading_ne_zero_of_eval_ne_zero splitPolynomial_left_ne_zero splitPolynomial_horiz_ne_zero
  root_re_lt_of_inBox_ne_zero)
open NonprincipalExponentCoefficient (TableMatches)
open NonprincipalExponentRightBox (GridCertified log_derivative_error_of_certified_box)
open QuadraticTaylorRightContour (precision read_precision)
open QuarticSplitLogDerivative (comparisonPrecision comparisonCost comparison_payment)
open OneSidedRightEdgeError (rightErrorStage right_error_of_pointwise)
open OneSidedSelectedAverage (selected_smoothed_average_of_contour)
open OneSidedRectangleResidues (crossed)
open OneSidedSplitPolynomial (splitPolynomial)
open OneSidedLocalMajorant (phi)
open OneSidedLeftMesh (abscissa meshDivisions safetyRadius)
open OneSidedHorizontalMesh (height horizontalDivisions)
open OneSidedHorizontalError (smoothingKernel)
open OneSidedPerronInversion (eulerPoint eulerPoint_re eulerPoint_im)
open OneSidedPrimeAverage (finitePrimePowerStep)
open ComplexQuarticBoxCover (InBox left)

variable {n : ℕ}

/-- The selected contour gives the actual nonprincipal smoothed average. -/
theorem selected_average
    (s : Finset ℕ) (α : ℕ → ℂ) (lead : ℂ) (C q h J L rightHeight D Y : PTm n)
    (e : Fin n → ℕ) (y H : ℕ) [NeZero (termValue q e)]
    (χ : DirichletCharacter ℂ (termValue q e)) (hχ : χ ≠ 1)
    (hh : 0 < termValue h e) (hrows : TableMatches C q h e χ)
    (hy : 1 ≤ y) (hH : 1 ≤ H) (hY : termValue Y e = y+H)
    (hL : 0 < termValue L e) (hD : 0 < termValue D e) (hJ : 1 ≤ termValue J e)
    (hlo : termValue J e+1 ≤ termValue rightHeight e)
    (hhi : termValue rightHeight e ≤ termValue J e+8)
    (hheight : 10^6*((termValue q e : ℝ)+20)^2*((termValue Y e : ℝ)+1)^3 ≤ (termValue J e : ℝ))
    (hc : GridCertified C q h J L rightHeight D e)
    (hApprox : ∀ z, ‖z-(anchor (termValue J e) : ℂ)‖ ≤ innerRadius (termValue J e) →
      ‖(splitPolynomial s α lead).eval z-χ.LFunction z‖ ≤
        (1/2 : ℝ)^(termValue (precision q J D (rightErrorStage J Y)) e)) :
    let jMax := termValue J e
    let N := meshDivisions s.card jMax (termValue Y e)
    let M := horizontalDivisions s.card
    let K := smoothingKernel y (termValue Y e) H
    ∃ a ≤ N, ∃ b ≤ M,
      let c := abscissa N a
      let T := height jMax M b
      c ∈ Icc (1/4 : ℝ) (3/8) ∧ T ∈ Icc (jMax : ℝ) ((jMax : ℝ)+1) ∧
      (∀ i ∈ s, c ≤ (α i).re → (α i).re ≤ 2 → |(α i).im| ≤ T → (α i).re < left (termValue L e)) ∧
      (∀ t : ℝ, (splitPolynomial s α lead).eval ⟨c,t⟩ ≠ 0) ∧
      (∀ i ∈ s, safetyRadius s.card < |T-(α i).im| ∧ safetyRadius s.card < |-T-(α i).im|) ∧
      (∑ v ∈ bins jMax, weight H v.1*(∫ t in bottom v..(bottom v+1), ‖phi s α lead 0 ⟨c,t⟩‖)) ≤
        2800*(∑ v ∈ bins jMax, weight H v.1*Real.log (1600*(termValue q e : ℝ)*(v.1+8)^2)) ∧
      ‖(∫ v : ℝ in (y : ℝ)..(termValue Y e : ℝ), finitePrimePowerStep χ (termValue Y e) v)/(H : ℂ)‖ ≤
        (∑ i ∈ crossed s α c 2 (-T) T, ‖K (α i)‖)+
          (‖∫ t in -T..T, phi s α lead 0 ⟨c,t⟩*K ⟨c,t⟩‖+2)/(2*Real.pi) := by
  let jMax := termValue J e
  let N := meshDivisions s.card jMax (termValue Y e)
  let M := horizontalDivisions s.card
  let P := splitPolynomial s α lead
  let k := precision q J D (rightErrorStage J Y)
  have hk' := read_precision q J D (rightErrorStage J Y) e
  have hk : 3 ≤ termValue k e := by unfold k; rw [hk',comparisonPrecision]; omega
  have hsmall : (1/2 : ℝ)^(termValue k e) ≤ 1/8 :=
    (pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num) hk).trans_eq (by norm_num)
  have hq : 0 < termValue q e := Nat.pos_of_ne_zero (NeZero.ne _)
  have hinputs (j : ℕ) (hj : j ≤ jMax) (c : ℂ) (hcre : c.re = 2) (hcim : |c.im| ≤ (j : ℝ)+1/2) :
      (∀ z ∈ sphere c (63/32), ‖P.eval z‖ ≤ 200*(termValue q e : ℝ)*(j+8)^2) ∧
        (1/8 : ℝ) ≤ ‖P.eval c‖ := by
    refine NonprincipalApproximantDiskBounds.approximant_disk_inputs χ hχ j P c hcre hcim ?_
    intro z hz
    have hj' : (j : ℝ) ≤ jMax := by exact_mod_cast hj
    exact (hApprox z (left_disk_mem_inner_disk jMax hcre (hcim.trans (by linarith)) hz)).trans hsmall
  obtain ⟨a,ha,b,hb,hc',hT,hls,hhs,hlcost,hhcost⟩ :=
    QuadraticContourInputs.select_lines_from_disk_inputs s α lead 0 (termValue q e) jMax H
      (termValue Y e) hq hJ (by simp) hinputs
  let c := abscissa N a
  let T := height jMax M b
  have hheight' : T ≤ (termValue rightHeight e : ℝ) := hT.2.trans (by exact_mod_cast hlo)
  have hcmp {z : ℂ} (hz : InBox (termValue L e) (termValue rightHeight e) z) :
      1/(4*(termValue D e : ℝ)) ≤ ‖P.eval z‖ ∧
        ‖P.derivative.eval z/P.eval z-deriv χ.LFunction z/χ.LFunction z‖ ≤
          (1/2 : ℝ)^(termValue (rightErrorStage J Y) e) := by
    have hpay := comparison_payment (termValue q e) (termValue J e) (termValue D e)
      (termValue (rightErrorStage J Y) e) hD
    have hε : (1/2 : ℝ)^(termValue k e) ≤ 1/(4*(termValue D e : ℝ)) := by
      unfold k; rw [hk']; exact hpay.1
    obtain ⟨hm,he⟩ := log_derivative_error_of_certified_box C q h J L rightHeight D e χ hχ hh hrows
      hL hD hhi hc P hε hApprox hz
    refine ⟨hm,he.trans ?_⟩
    have h := hpay.2
    unfold comparisonCost at h
    push_cast at h
    simpa only [k,hk'] using h
  have hmargin (z : ℂ) (hz : InBox (termValue L e) (termValue rightHeight e) z) : P.eval z ≠ 0 :=
    eval_ne_zero_of_lower hD (hcmp hz).1
  have hlead : lead ≠ 0 :=
    leading_ne_zero_of_eval_ne_zero (hmargin ⟨2,0⟩ (inBox_two hL (by simp [Nat.cast_nonneg])))
  have hleft := splitPolynomial_left_ne_zero hlead hls
  have haverage := selected_smoothed_average_of_contour χ hχ s α lead y (termValue Y e) H
    hy hH hY hJ hc' hT hheight hhs hleft
    (fun x => ⟨splitPolynomial_horiz_ne_zero hlead (fun i hi => (hhs i hi).1) x,
      splitPolynomial_horiz_ne_zero hlead (fun i hi => (hhs i hi).2) x⟩)
    (fun t ht => hmargin _ (inBox_two hL (ht.trans hheight'))) hhcost fun hy₀ hh₀ hY' hT₀ => by
    refine right_error_of_pointwise J Y e hy₀ hh₀ hY' hT₀ hT.2
      (fun z => phi s α lead 0 z+deriv χ.LFunction z/χ.LFunction z) ?_
    intro t ht
    have heuler : eulerPoint t = ⟨2,t⟩ := Complex.ext (eulerPoint_re t) (eulerPoint_im t)
    have hφ : phi s α lead 0 (eulerPoint t) = -(P.derivative.eval (eulerPoint t)/P.eval (eulerPoint t)) := by
      rw [phi,zero_div,AddZeroClass.add_zero,logDeriv_apply]
      change -(deriv (fun z => P.eval z) (eulerPoint t)/P.eval (eulerPoint t)) = _
      rw [Polynomial.deriv]
    rw [hφ,neg_add_eq_sub,norm_sub_rev,heuler]
    exact (hcmp (inBox_two hL (ht.trans hheight'))).2
  exact ⟨a,ha,b,hb,hc',hT,fun i hi _ hr ht => root_re_lt_of_inBox_ne_zero hheight' hmargin i hi hr ht,
    hleft,hhs,hlcost,haverage⟩

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.NonprincipalSelectedAverage
