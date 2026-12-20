import IPRADerivations.AnalyticNumberTheory.Perron.OneSidedSelectedAverage
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Right.OneSidedRightEdgeError
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quadratic.QuadraticTaylorContour
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quadratic.QuadraticRightEdgeError

/-!
# Smoothed quadratic prime-power bound on the selected report rectangle

The literal split provides one common rectangle, including the charged
left side and crossed zeros. The checked Euler comparison and kernel
identity pay the remaining smoothed contour errors.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.QuadraticTaylorSmoothedBound

open_ipra
open Complex Set
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open StandardGaussian (readGaussian)
open QuadraticTaylorSplit (reportRoots leading reportPolynomial)
open QuadraticTaylorRightContour (precision)
open QuadraticTaylorContour (report_contour)
open QuadraticCharacterReading (character)
open QuadraticRightBoxGrid (GridCertified)
open QuadraticRightEdgeError (report_right_error)
open QuarticTaylorContour (weight bins bottom eval_ne_zero_of_lower)
open OneSidedLeftMesh (abscissa meshDivisions safetyRadius)
open OneSidedHorizontalMesh (height horizontalDivisions)
open OneSidedLocalMajorant (phi)
open OneSidedRectangleResidues (crossed)
open OneSidedHorizontalError (smoothingKernel)
open OneSidedPrimeAverage (finitePrimePowerStep)
open OneSidedRightEdgeError (rightErrorStage)
open OneSidedSelectedAverage (selected_smoothed_average_of_contour)
open scoped Interval BigOperators

variable {n : ℕ}

/-- The exact smoothed prime average on the report's selected rectangle,
with the left side and crossed roots still displayed as finite charges. -/
theorem report_smoothed_average_bound
    (q J L rightHeight D Y : PTm n) (e : Fin n → ℕ) (y H : ℕ)
    (hy : 1 ≤ y) (hH : 1 ≤ H) (hY : termValue Y e = y+H)
    (hq : Nat.Prime (termValue q e)) (hq₂ : termValue q e ≠ 2) (hL : 0 < termValue L e)
    (hD : 0 < termValue D e) (hJ : 1 ≤ termValue J e)
    (hlo : termValue J e+1 ≤ termValue rightHeight e)
    (hhi : termValue rightHeight e ≤ termValue J e+8)
    (hheight : 10^6*((termValue q e : ℝ)+20)^2*((termValue Y e : ℝ)+1)^3 ≤
      (termValue J e : ℝ))
    (hc : GridCertified (termValue q e) (termValue J e) (termValue L e) (termValue rightHeight e)
      (termValue D e)) :
    letI : NeZero (termValue q e) := ⟨hq.ne_zero⟩
    let s := rightErrorStage J Y
    let k := precision q J D s
    let R := reportRoots q J k
    let ids := Finset.range (termValue (length R) e)
    let α := fun i => readGaussian (entry R (num i)) e
    let lead := readGaussian (leading q J k) e
    let χ := character (termValue q e) hq
    let K := smoothingKernel y (termValue Y e) H
    let jMax := termValue J e
    let N := meshDivisions ids.card jMax (termValue Y e)
    let M := horizontalDivisions ids.card
    ∃ a ≤ N, ∃ b ≤ M,
      let c := abscissa N a
      let T := height jMax M b
      c ∈ Icc (1/4 : ℝ) (3/8) ∧ T ∈ Icc (jMax : ℝ) ((jMax : ℝ)+1) ∧
      (∀ i ∈ ids, c ≤ (α i).re → (α i).re ≤ 2 → |(α i).im| ≤ T →
        (α i).re < ComplexQuarticBoxCover.left (termValue L e)) ∧
      (∀ t : ℝ, (reportPolynomial q J k e).eval ⟨c,t⟩ ≠ 0) ∧
      (∀ i ∈ ids, safetyRadius ids.card < |T-(α i).im| ∧ safetyRadius ids.card < |-T-(α i).im|) ∧
      (∑ v ∈ bins jMax, weight H v.1*(∫ t in bottom v..(bottom v+1), ‖phi ids α lead 0 ⟨c,t⟩‖)) ≤
        2800*(∑ v ∈ bins jMax, weight H v.1*
          Real.log (1600*(termValue q e : ℝ)*(v.1+8)^2)) ∧
      ‖(∫ v : ℝ in (y : ℝ)..(termValue Y e : ℝ), finitePrimePowerStep χ (termValue Y e) v)/(H : ℂ)‖ ≤
        (∑ i ∈ crossed ids α c 2 (-T) T, ‖K (α i)‖)+
          (‖∫ t in -T..T, phi ids α lead 0 ⟨c,t⟩*K ⟨c,t⟩‖+2)/(2*Real.pi) := by
  let : NeZero (termValue q e) := ⟨hq.ne_zero⟩
  let s := rightErrorStage J Y
  let k := precision q J D s
  let R := reportRoots q J k
  let ids := Finset.range (termValue (length R) e)
  let α := fun i => readGaussian (entry R (num i)) e
  let lead := readGaussian (leading q J k) e
  let χ := character (termValue q e) hq
  let jMax := termValue J e
  let M := horizontalDivisions ids.card
  obtain ⟨a,ha,b,hb,hc',hT,_,hhs,hleft,hhoriz,hright,hcut,hleft_cost,hhoriz_cost⟩ :=
    report_contour q J L rightHeight D s e H (termValue Y e) hq hq₂ hL hD hJ hlo hhi hc
  have hTH : height jMax M b ≤ (termValue rightHeight e : ℝ) := hT.2.trans (by exact_mod_cast hlo)
  exact ⟨a,ha,b,hb,hc',hT,hcut,hleft,hhs,hleft_cost,
    selected_smoothed_average_of_contour χ ids α lead
      y (termValue Y e) H hy hH hY hJ hc' hT hheight hhs hleft hhoriz
      (fun t ht => eval_ne_zero_of_lower hD (hright t ht).1) hhoriz_cost
      fun hy₀ hh₀ hY' hT₀ => report_right_error q J L rightHeight D Y e hy₀ hh₀ hY' hT₀ hT.2 hTH hq hq₂ hL hD hhi hc⟩

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.QuadraticTaylorSmoothedBound
