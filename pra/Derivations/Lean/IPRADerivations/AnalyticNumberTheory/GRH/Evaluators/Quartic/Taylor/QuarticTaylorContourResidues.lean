import IPRADerivations.Analysis.Complex.Contours.OneSidedRectangleResidues
import IPRADerivations.Analysis.Complex.Contours.OneSidedHorizontalError
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quartic.Taylor.QuarticTaylorContour

/-!
# The signed contour identity on the selected quartic rectangle

Use the report's smoothing kernel and the exact ordinary-complex reading
of the computed Gaussian rational split. The occurrence indices on the
right are the indices of the translated factors in the actual table.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.QuarticTaylorContourResidues

open_ipra
open Complex Set
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open StandardGaussian (readGaussian)
open QuarticTaylorDiskProgram (reportRoots leading)
open QuarticTaylorReturnedFactors (reportPolynomial)
open QuarticTaylorRightScan (precision)
open QuarticTaylorContour (report_contour)
open ComplexQuarticBoxCover (GridCertified)
open OneSidedRectangleIntegral (rectIntegral)
open OneSidedRectangleResidues (crossed)
open OneSidedHorizontalError (smoothingKernel)
open OneSidedLeftMesh (abscissa meshDivisions)
open OneSidedHorizontalMesh (height horizontalDivisions)
open OneSidedLocalMajorant (phi)
open scoped BigOperators

export OneSidedHorizontalError (smoothingKernel_right)

variable {n : ℕ}

export OneSidedRectangleResidues (boundary_ne_zero_of_edges split_report_signed_residues)

/-- The contour identity holds for the actual split at the given selected
edges. The right-edge margin from the grid check pays for nonvanishing. -/
theorem report_signed_residues (m J k : PTm n) (e : Fin n → ℕ) {σ T y Y h : ℝ}
    (hσ : σ ∈ Icc (1/4 : ℝ) (3/8)) (hT : 0 ≤ T)
    (hy : 0 < y) (hY : 0 < Y) (hh : 0 < h)
    (hleft : ∀ t : ℝ, (reportPolynomial m J k e).eval ⟨σ,t⟩ ≠ 0)
    (hhoriz : ∀ x : ℝ, (reportPolynomial m J k e).eval ⟨x,T⟩ ≠ 0 ∧
      (reportPolynomial m J k e).eval ⟨x,-T⟩ ≠ 0)
    (hright : ∀ t : ℝ, |t| ≤ T → (reportPolynomial m J k e).eval ⟨2,t⟩ ≠ 0) :
    let R := reportRoots m J k
    let ids := Finset.range (termValue (length R) e)
    let α := fun i => readGaussian (entry R (num i)) e
    let lead := readGaussian (leading m J k) e
    let K := smoothingKernel y Y h
    rectIntegral (fun z => phi ids α lead 0 z*K z) σ 2 (-T) T =
      -((2 : ℂ)*Real.pi*I)*(∑ i ∈ crossed ids α σ 2 (-T) T, K (α i)) :=
  split_report_signed_residues _ _ _ hσ hT hy hY hh hleft hhoriz hright

/-- The same finite mesh indices supplied by the contour theorem also
supply the signed kernel identity, under the original finite grid guard. -/
theorem select_report_signed_residues
    (m J L rightHeight D s : PTm n) (e : Fin n → ℕ) (H Y₀ : ℕ) {y Y h : ℝ}
    (hy : 0 < y) (hY : 0 < Y) (hh : 0 < h)
    (hm : Nat.Prime (4*termValue m e+1)) (hL : 0 < termValue L e)
    (hD : 0 < termValue D e) (hJ : 1 ≤ termValue J e)
    (hlo : termValue J e+1 ≤ termValue rightHeight e)
    (hhi : termValue rightHeight e ≤ termValue J e+8)
    {stages radii}
    (hc : GridCertified (termValue m e) (termValue L e) (termValue rightHeight e)
      (termValue D e) stages radii) :
    let k := precision m J D s
    let R := reportRoots m J k
    let ids := Finset.range (termValue (length R) e)
    let α := fun i => readGaussian (entry R (num i)) e
    let lead := readGaussian (leading m J k) e
    let K := smoothingKernel y Y h
    let N := meshDivisions ids.card (termValue J e) Y₀
    let M := horizontalDivisions ids.card
    ∃ a ≤ N, ∃ b ≤ M,
      let σ := abscissa N a
      let T := height (termValue J e) M b
      σ ∈ Icc (1/4 : ℝ) (3/8) ∧ T ∈ Icc (termValue J e : ℝ) ((termValue J e : ℝ)+1) ∧
      rectIntegral (fun z => phi ids α lead 0 z*K z) σ 2 (-T) T =
        -((2 : ℂ)*Real.pi*I)*(∑ i ∈ crossed ids α σ 2 (-T) T, K (α i)) := by
  obtain ⟨a,ha,b,hb,hσ,hT,_,_,hleft,hhoriz,hright,_,_,_⟩ :=
    report_contour m J L rightHeight D s e H Y₀ hm hL hD hJ hlo hhi hc
  refine ⟨a,ha,b,hb,hσ,hT,report_signed_residues m J _ e hσ ?_ hy hY hh hleft hhoriz ?_⟩
  · exact (Nat.cast_nonneg (α := ℝ) (termValue J e)).trans hT.1
  · intro t ht he
    have hmgn := (hright t ht).1
    rw [he,norm_zero] at hmgn
    have hD' : 0 < (termValue D e : ℝ) := by exact_mod_cast hD
    exact (not_le_of_gt (one_div_pos.2 (mul_pos (by norm_num) hD'))) hmgn

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.QuarticTaylorContourResidues
