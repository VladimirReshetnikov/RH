import IPRADerivations.Analysis.Complex.Contours.OneSidedHorizontalSelection
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quartic.Taylor.QuarticTaylorDiskError

/-!
# Horizontal edges for the computed quartic approximant

Select root sublists at the two actual disk centers and apply the common
height to the regularized logarithmic derivative. The resulting finite
mesh height is in the ordinary complex model, with explicit separation
from every root returned by the scheduled rational split.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OneSidedHorizontalContour

open MeasureTheory Metric Set
open OneSidedSplitPolynomial OneSidedLocalMajorant OneSidedPoleAverage
open OneSidedHorizontalMean OneSidedLeftMesh OneSidedHorizontalMesh OneSidedRadiusChoice
open scoped Interval BigOperators

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open StandardGaussian (readGaussian)
open QuarticTaylorDiskProgram (leading reportRoots)

/-- The same returned Gaussian-rational root list has a common clear rational
height and the two original horizontal logarithmic-derivative integrals obey
the report's budget. Both end disks are supplied by the computed approximant. -/
theorem report_horizontal_phi {n : ℕ} (m J k : PTm n) (e : Fin n → ℕ)
    (hm : Nat.Prime (4*termValue m e+1)) (hk : 3 ≤ termValue k e)
    (hJ : 1 ≤ termValue J e) :
    let s := Finset.range (termValue (length (reportRoots m J k)) e)
    let α := fun i => readGaussian (entry (reportRoots m J k) (num i)) e
    let leadingValue := readGaussian (leading m J k) e
    let N := horizontalDivisions s.card
    let η := safetyRadius s.card
    ∃ i ≤ N, let T := height (termValue J e) N i
      T ∈ Icc (termValue J e : ℝ) ((termValue J e : ℝ)+1) ∧
      (∀ j ∈ s, η < |T-(α j).im| ∧ η < |-T-(α j).im|) ∧
      (∫ x : ℝ in (1/4)..2, ‖phi s α leadingValue 0 ⟨x,T⟩‖) +
        (∫ x : ℝ in (1/4)..2, ‖phi s α leadingValue 0 ⟨x,-T⟩‖) ≤
          7200*Real.log (1600*((4*termValue m e+1 : ℕ) : ℝ)*((termValue J e : ℝ)+8)^2) := by
  dsimp only
  let j := termValue J e
  let q := 4*termValue m e+1
  let s := Finset.range (termValue (length (reportRoots m J k)) e)
  let α := fun i => readGaussian (entry (reportRoots m J k) (num i)) e
  let leadingValue := readGaussian (leading m J k) e
  let top : ℂ := ⟨2,(j : ℝ)+1/2⟩
  let bottom : ℂ := ⟨2,-((j : ℝ)+1/2)⟩
  have ht : |top.im| ≤ (j : ℝ)+1/2 := by
    rw [abs_of_nonneg (by positivity)]
  have hb : |bottom.im| ≤ (j : ℝ)+1/2 := by
    rw [abs_neg,abs_of_nonneg (by positivity)]
  have hTop := QuarticTaylorDiskError.report_disk_inputs m J k e hm hk j le_rfl top rfl ht
  have hBottom := QuarticTaylorDiskError.report_disk_inputs m J k e hm hk j le_rfl bottom rfl hb
  exact select_horizontal_phi_from_disks s α leadingValue 0 q j (by dsimp [q]; omega) hJ (by simp)
    top bottom rfl rfl rfl rfl hTop.1 hBottom.1 hTop.2 hBottom.2

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OneSidedHorizontalContour
