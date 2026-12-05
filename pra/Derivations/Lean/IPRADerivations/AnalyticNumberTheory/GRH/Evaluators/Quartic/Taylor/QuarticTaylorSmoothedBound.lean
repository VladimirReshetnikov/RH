import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Rectangles.OneSidedSelectedAverage

/-!
# The selected quartic rectangle bounds the smoothed prime count

One choice of rational edges certifies the signed identity, both small
errors, the real-part cutoff for crossed roots, and the weighted left
budget. The resulting prime-average bound retains the actual weighted
left integral and sum over returned root occurrences.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.QuarticTaylorSmoothedBound

open_ipra
open Complex MeasureTheory Set
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open StandardGaussian (readGaussian)
open QuarticTaylorDiskProgram (reportRoots leading)
open QuarticTaylorReturnedFactors (reportPolynomial)
open QuarticTaylorRightScan (precision)
open QuarticTaylorContour (report_contour weight bins bottom eval_ne_zero_of_lower)
open QuarticCharacterReading (character)
open ComplexQuarticTableReading (character_ne_principal)
open ComplexQuarticBoxCover (GridCertified)
open OneSidedLeftMesh (abscissa meshDivisions safetyRadius)
open OneSidedHorizontalMesh (height horizontalDivisions)
open OneSidedLocalMajorant (phi)
open OneSidedRectangleResidues (crossed)
open OneSidedHorizontalError (smoothingKernel)
open OneSidedPrimeAverage (finitePrimePowerStep)
open OneSidedRightEdgeError (rightErrorStage report_right_error)
open OneSidedSelectedAverage (selected_smoothed_average_of_contour)
open scoped Interval BigOperators

variable {n : ℕ}

/-- The exact smoothed prime average on the report's selected rectangle,
with the left side and crossed roots still displayed as finite charges. -/
theorem report_smoothed_average_bound
    (m J L rightHeight D Y : PTm n) (e : Fin n → ℕ) (y H : ℕ)
    (hy : 1 ≤ y) (hH : 1 ≤ H) (hY : termValue Y e = y+H)
    (hm : Nat.Prime (4*termValue m e+1)) (hL : 0 < termValue L e)
    (hD : 0 < termValue D e) (hJ : 1 ≤ termValue J e)
    (hlo : termValue J e+1 ≤ termValue rightHeight e)
    (hhi : termValue rightHeight e ≤ termValue J e+8)
    (hheight : 10^6*((4*termValue m e+1 : ℕ)+20 : ℝ)^2*((termValue Y e : ℝ)+1)^3 ≤
      (termValue J e : ℝ))
    {stages radii}
    (hc : GridCertified (termValue m e) (termValue L e) (termValue rightHeight e)
      (termValue D e) stages radii) :
    let s := rightErrorStage J Y
    let k := precision m J D s
    let R := reportRoots m J k
    let ids := Finset.range (termValue (length R) e)
    let α := fun i => readGaussian (entry R (num i)) e
    let lead := readGaussian (leading m J k) e
    let χ := character (termValue m e) hm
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
      (∀ t : ℝ, (reportPolynomial m J k e).eval ⟨c,t⟩ ≠ 0) ∧
      (∀ i ∈ ids, safetyRadius ids.card < |T-(α i).im| ∧ safetyRadius ids.card < |-T-(α i).im|) ∧
      (∑ v ∈ bins jMax, weight H v.1*(∫ t in bottom v..(bottom v+1), ‖phi ids α lead 0 ⟨c,t⟩‖)) ≤
        2800*(∑ v ∈ bins jMax, weight H v.1*
          Real.log (1600*((4*termValue m e+1 : ℕ) : ℝ)*(v.1+8)^2)) ∧
      ‖(∫ v : ℝ in (y : ℝ)..(termValue Y e : ℝ), finitePrimePowerStep χ (termValue Y e) v)/(H : ℂ)‖ ≤
        (∑ i ∈ crossed ids α c 2 (-T) T, ‖K (α i)‖)+
          (‖∫ t in -T..T, phi ids α lead 0 ⟨c,t⟩*K ⟨c,t⟩‖+2)/(2*Real.pi) := by
  let s := rightErrorStage J Y
  let k := precision m J D s
  let R := reportRoots m J k
  let ids := Finset.range (termValue (length R) e)
  let α := fun i => readGaussian (entry R (num i)) e
  let lead := readGaussian (leading m J k) e
  let χ := character (termValue m e) hm
  let jMax := termValue J e
  let M := horizontalDivisions ids.card
  letI : NeZero (4*termValue m e+1) := ⟨hm.ne_zero⟩
  obtain ⟨a,ha,b,hb,hc',hT,_,hhs,hleft,hhoriz,hright,hcut,hleft_cost,hhoriz_cost⟩ :=
    report_contour m J L rightHeight D s e H (termValue Y e) hm hL hD hJ hlo hhi hc
  have hTH : height jMax M b ≤ (termValue rightHeight e : ℝ) := hT.2.trans (by exact_mod_cast hlo)
  exact ⟨a,ha,b,hb,hc',hT,hcut,hleft,hhs,hleft_cost,
    selected_smoothed_average_of_contour χ (character_ne_principal _ hm) ids α lead
      y (termValue Y e) H hy hH hY hJ hc' hT hheight hhs hleft hhoriz
      (fun t ht => eval_ne_zero_of_lower hD (hright t ht).1) hhoriz_cost
      fun hy₀ hh₀ hY' hT₀ => report_right_error m J L rightHeight D Y e hy₀ hh₀ hY' hT₀ hT.2 hTH hm hL hD hhi hc⟩

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.QuarticTaylorSmoothedBound
