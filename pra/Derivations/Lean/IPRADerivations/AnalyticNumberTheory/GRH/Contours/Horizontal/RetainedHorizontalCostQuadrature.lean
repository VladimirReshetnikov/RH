import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Horizontal.RetainedHorizontalCostSample
import IPRADerivations.Analysis.Complex.Contours.OneSidedPoleQuadrature

/-! # Explicit quadrature error for the original horizontal marked cost -/

set_option autoImplicit false
set_option maxHeartbeats 560000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedHorizontalCostQuadrature

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalMetric (qsub)
open RetainedHorizontalCostSample (reportPoint roundedNumerator report_sample_error)
open RetainedSelectedMeshSchedule (safetyDenominator)
open RetainedRectangleRootSelection (physicalRoot)
open OneSidedPoleQuadrature (horizontal_majorant_mesh)
open OneSidedPoleAverage (leftMajorant truncatedPole)
open OneSidedHorizontalMean (horizontalCost)
open OneSidedHorizontalMesh (height horizontalDivisions)
open OneSidedLeftMesh (safetyRadius safetyRadius_pos)
open StandardGaussianFiniteFolds (eval_numeral)
open Set MeasureTheory
open scoped BigOperators Interval

variable {n : ℕ}

/-- The original integral differs from the rounded row cost only by the
explicit mesh and sample rounding errors. The height and safety radius
are the original marked parameters. -/
theorem report_side_cost_error (J R b Q W : PTm n) (top : Bool) (P : Finset ℕ) (e : Fin n → ℕ)
    (d : ℝ) (hQ : 0 < termValue Q e) (hW : 0 < termValue W e) :
    let η := safetyRadius (termValue (length R) e)
    let T := height (termValue J e) (horizontalDivisions (termValue (length R) e)) (termValue b e)
    let t := if top then T else -T
    let δ : ℝ := 7/(4*(termValue Q e : ℝ))
    let α := fun j => physicalRoot (entry R (num j)) J e
    let cost := horizontalCost P α d η t
    let sample := fun i j => (termValue (roundedNumerator W (safetyDenominator R)
      (qsub (reportPoint J R b Q (num i) top) (entry R (num j)))) e : ℝ)/termValue W e
    let score := 7/4*(850*d+2) + δ*∑ i ∈ Finset.range (termValue Q e), ∑ j ∈ P, sample i j
    let meshError := (termValue Q e : ℝ)*((P.card : ℝ)/η^2)*δ^2
    let roundingError := 7/4*((P.card : ℝ)/termValue W e)
    cost ≤ score+meshError ∧ score ≤ cost+meshError+roundingError := by
  intro η T t δ α cost sample score meshError roundingError
  let q := termValue Q e
  let F := fun x : ℝ => leftMajorant P α d η ⟨x,t⟩
  let regular := δ*∑ i ∈ Finset.range q, F (1/4+(i : ℝ)*δ)
  have heta : 0 < η := safetyRadius_pos _
  have hδ : 0 ≤ δ := by dsimp only [δ]; positivity
  have paid : (q : ℝ)*δ = 7/4 := by
    have hq : (0 : ℝ) < termValue Q e := Nat.cast_pos.mpr hQ
    dsimp only [q,δ]
    field_simp [hq.ne']
  have mesh : |cost-regular| ≤ meshError := horizontal_majorant_mesh P α d η t heta q hQ
  have hx (i : ℕ) : (1/4 : ℝ)+(i : ℝ)*δ = 1/4+7*(i : ℝ)/(4*termValue Q e) := by
    dsimp only [δ]
    ring
  have sampled (i j : ℕ) :
      truncatedPole (α j) η ⟨1/4+(i : ℝ)*δ,t⟩ ≤ sample i j ∧
        sample i j ≤ truncatedPole (α j) η ⟨1/4+(i : ℝ)*δ,t⟩+1/termValue W e := by
    have h := report_sample_error J R b Q (num i) W (entry R (num j)) top e hQ hW
    rw [hx]
    exact ⟨by simpa only [η,t,T,α,sample,eval_numeral] using h.1,
      by simpa only [η,t,T,α,sample,eval_numeral] using h.2.le⟩
  have read_regular :
      regular = 7/4*(850*d+2)+δ*∑ i ∈ Finset.range q,
        ∑ j ∈ P, truncatedPole (α j) η ⟨1/4+(i : ℝ)*δ,t⟩ := by
    dsimp only [regular,F,leftMajorant]
    rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul,_root_.mul_add, ← _root_.mul_assoc,
      _root_.mul_comm δ (q : ℝ),paid]
  have low : regular ≤ score := by
    rw [read_regular]
    exact _root_.add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => (sampled i j).1) hδ)
  have hi : score ≤ regular+roundingError := by
    have sup := Finset.sum_le_sum (s := Finset.range q) fun i _ =>
      Finset.sum_le_sum (s := P) fun j _ => (sampled i j).2
    have total := mul_le_mul_of_nonneg_left sup hδ
    simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul,_root_.mul_add] at total
    rw [show δ * ((q : ℝ)*((P.card : ℝ)*(1/termValue W e))) = roundingError by
      rw [← _root_.mul_assoc, _root_.mul_comm δ (q : ℝ), paid]
      dsimp only [roundingError]
      ring] at total
    rw [read_regular]
    dsimp only [score]
    linarith
  obtain ⟨left, right⟩ := abs_le.1 mesh
  exact ⟨by linarith, by linarith⟩

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedHorizontalCostQuadrature
