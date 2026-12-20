import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quadratic.QuadraticTaylorRightContour
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quartic.Taylor.QuarticTaylorContour

/-!
# The original selected contour for the actual quadratic split

Combine the left and horizontal mesh selections with the certified
quadratic right box on the same returned split polynomial.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.QuadraticTaylorContour

open_ipra
open Set
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open StandardGaussian (readGaussian)
open QuadraticTaylorSplit (reportRoots leading reportPolynomial)
open QuadraticTaylorDiskError (select_report_lines)
open QuadraticTaylorRightContour (precision read_precision certified_log_derivative returned_root_real_lt)
open QuadraticCharacterReading (character)
open QuadraticRightBoxGrid (GridCertified)
open QuarticTaylorContour (bins bottom weight inBox_two eval_ne_zero_of_lower
  splitPolynomial_left_ne_zero splitPolynomial_horiz_ne_zero)
open OneSidedSplitPolynomial (leading_ne_zero_of_eval_ne_zero)
open OneSidedLeftMesh (abscissa meshDivisions safetyRadius)
open OneSidedHorizontalMesh (height horizontalDivisions)
open OneSidedLocalMajorant (phi)
open scoped Interval BigOperators

variable {n : ℕ}

/-- Select the complete original rectangle from one certified box and
one literal split, with the original weighted left and horizontal bounds. -/
theorem report_contour (q J L rightHeight D s : PTm n) (e : Fin n → ℕ) (H Y : ℕ)
    (hq : Nat.Prime (termValue q e)) (hq₂ : termValue q e ≠ 2) (hL : 0 < termValue L e)
    (hD : 0 < termValue D e) (hJ : 1 ≤ termValue J e)
    (hlo : termValue J e+1 ≤ termValue rightHeight e)
    (hhi : termValue rightHeight e ≤ termValue J e+8)
    (hc : GridCertified (termValue q e) (termValue J e) (termValue L e) (termValue rightHeight e)
      (termValue D e)) :
    letI : NeZero (termValue q e) := ⟨hq.ne_zero⟩
    let k := precision q J D s
    let R := reportRoots q J k
    let ids := Finset.range (termValue (length R) e)
    let α := fun i => readGaussian (entry R (num i)) e
    let leadingValue := readGaussian (leading q J k) e
    let P := reportPolynomial q J k e
    let F := (character (termValue q e) hq).LFunction
    let modulus := termValue q e
    let jMax := termValue J e
    let d := fun j : ℕ => Real.log (1600*(modulus : ℝ)*(j+8)^2)
    let N := meshDivisions ids.card jMax Y
    let M := horizontalDivisions ids.card
    ∃ a ≤ N, ∃ b ≤ M,
      let c := abscissa N a
      let T := height jMax M b
      c ∈ Icc (1/4) (3/8) ∧ T ∈ Icc (jMax : ℝ) (jMax+1) ∧
      (∀ i ∈ ids, safetyRadius ids.card < |c-(α i).re|) ∧
      (∀ i ∈ ids, safetyRadius ids.card < |T-(α i).im| ∧
        safetyRadius ids.card < |-T-(α i).im|) ∧
      (∀ t : ℝ, P.eval ⟨c,t⟩ ≠ 0) ∧
      (∀ x : ℝ, P.eval ⟨x,T⟩ ≠ 0 ∧ P.eval ⟨x,-T⟩ ≠ 0) ∧
      (∀ t : ℝ, |t| ≤ T → 1/(4*(termValue D e : ℝ)) ≤ ‖P.eval ⟨2,t⟩‖ ∧
        ‖P.derivative.eval ⟨2,t⟩/P.eval ⟨2,t⟩-deriv F ⟨2,t⟩/F ⟨2,t⟩‖ ≤
          (1/2 : ℝ)^(termValue s e)) ∧
      (∀ i ∈ ids, c ≤ (α i).re → (α i).re ≤ 2 → |(α i).im| ≤ T →
        (α i).re < ComplexQuarticBoxCover.left (termValue L e)) ∧
      (∑ v ∈ bins jMax, weight H v.1*(∫ t in bottom v..(bottom v+1),
        ‖phi ids α leadingValue 0 ⟨c,t⟩‖)) ≤
          2800*(∑ v ∈ bins jMax, weight H v.1*d v.1) ∧
      (∫ x in (1/4)..2, ‖phi ids α leadingValue 0 ⟨x,T⟩‖)+
        (∫ x in (1/4)..2, ‖phi ids α leadingValue 0 ⟨x,-T⟩‖) ≤ 7200*d jMax := by
  let : NeZero (termValue q e) := ⟨hq.ne_zero⟩
  let k := precision q J D s
  let R := reportRoots q J k
  let ids := Finset.range (termValue (length R) e)
  let α := fun i => readGaussian (entry R (num i)) e
  let leadingValue := readGaussian (leading q J k) e
  let jMax := termValue J e
  let N := meshDivisions ids.card jMax Y
  let M := horizontalDivisions ids.card
  have hk : 3 ≤ termValue k e := by
    rw [show termValue k e = _ from read_precision q J D s e,
      QuarticSplitLogDerivative.comparisonPrecision]
    omega
  obtain ⟨a,ha,b,hb,hcleft,hT,hleft,hhoriz,hleft_cost,hhoriz_cost⟩ :=
    select_report_lines q J k e H Y hq hq₂ hJ hk
  let T := height jMax M b
  have hlead : leadingValue ≠ 0 := leading_ne_zero_of_eval_ne_zero (s := ids) (α := α) (z := ⟨2,0⟩) <|
    eval_ne_zero_of_lower (P := reportPolynomial q J k e) hD
      (certified_log_derivative q J L rightHeight D s e hq hq₂ hL hD hhi hc
        (inBox_two hL (by simp [Nat.cast_nonneg]))).1
  have hheight : T ≤ (termValue rightHeight e : ℝ) := hT.2.trans (by exact_mod_cast hlo)
  refine ⟨a,ha,b,hb,hcleft,hT,hleft,hhoriz,
    splitPolynomial_left_ne_zero hlead hleft,
    fun x => ⟨splitPolynomial_horiz_ne_zero hlead (fun i hi => (hhoriz i hi).1) x,
      splitPolynomial_horiz_ne_zero hlead (fun i hi => (hhoriz i hi).2) x⟩,
    fun t ht => certified_log_derivative q J L rightHeight D s e hq hq₂ hL hD hhi hc (inBox_two hL (ht.trans hheight)),
    fun i hi _ hr ht => returned_root_real_lt q J L rightHeight D s e hq hq₂ hL hD hhi hc i
      (Finset.mem_range.1 hi) (hr.trans (by norm_num)) (ht.trans hheight),
    hleft_cost,hhoriz_cost⟩

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.QuadraticTaylorContour
