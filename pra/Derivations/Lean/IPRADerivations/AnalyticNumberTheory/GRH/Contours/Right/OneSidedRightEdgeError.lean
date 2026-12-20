import IPRADerivations.AnalyticNumberTheory.Perron.OneSidedRightEdgeBudget
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quartic.Taylor.QuarticTaylorContour

/-!
# Right-edge error for the certified quartic split
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OneSidedRightEdgeError

open_ipra
open Complex MeasureTheory Set
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open StandardGaussian (readGaussian)
open QuarticTaylorDiskProgram (reportRoots leading)
open QuarticTaylorReturnedFactors (reportPolynomial)
open QuarticTaylorRightScan (precision)
open QuarticTaylorRightContour (certified_log_derivative)
open QuarticTaylorContour (cutoff_lt_two)
open QuarticCharacterReading (character)
open ComplexQuarticBoxCover (GridCertified)
open OneSidedPerronInversion (eulerPoint eulerPoint_re eulerPoint_im)
open OneSidedHorizontalError (smoothingKernel)
open OneSidedLocalMajorant (phi)
open scoped Interval

variable {n : ℕ}

/-- The right-side comparison error is strictly below one for the same
Euler line, smoothing kernel, and literal precision used on the contour. -/
theorem report_right_error
    (m J L H D Y : PTm n) (e : Fin n → ℕ) {y h T : ℝ}
    (hy : 0 < y) (hh : 0 < h) (hY : (termValue Y e : ℝ) = y+h)
    (hT : 0 ≤ T) (hTJ : T ≤ (termValue J e : ℝ)+1) (hTH : T ≤ (termValue H e : ℝ))
    (hm : Nat.Prime (4*termValue m e+1)) (hL : 0 < termValue L e)
    (hD : 0 < termValue D e) (hHJ : termValue H e ≤ termValue J e+8)
    {stages radii}
    (hc : GridCertified (termValue m e) (termValue L e) (termValue H e) (termValue D e) stages radii) :
    let s := rightErrorStage J Y
    let k := precision m J D s
    let R := reportRoots m J k
    let ids := Finset.range (termValue (length R) e)
    let α := fun i => readGaussian (entry R (num i)) e
    let lead := readGaussian (leading m J k) e
    let F := (character (termValue m e) hm).LFunction
    let K := smoothingKernel y (termValue Y e) h
    ‖∫ t in -T..T, (phi ids α lead 0 (eulerPoint t)+deriv F (eulerPoint t)/F (eulerPoint t)) *
      K (eulerPoint t)‖ < 1 := by
  intro s k R ids α lead
  let P := reportPolynomial m J k e
  let F := (character (termValue m e) hm).LFunction
  apply right_error_of_pointwise J Y e hy hh hY hT hTJ
    (fun z => phi ids α lead 0 z+deriv F z/F z)
  intro t ht
  have hb : ComplexQuarticBoxCover.InBox (termValue L e) (termValue H e) (eulerPoint t) := by
    refine ⟨?_,?_,?_⟩
    · rw [eulerPoint_re]
      exact (cutoff_lt_two _ hL).le
    · rw [eulerPoint_re]
      norm_num
    · rw [eulerPoint_im]
      exact ht.trans hTH
  have hcmp := (certified_log_derivative m J L H D s e hm hL hD hHJ hc hb).2
  have hϕ : phi ids α lead 0 (eulerPoint t) =
      -(P.derivative.eval (eulerPoint t)/P.eval (eulerPoint t)) := by
    rw [phi,zero_div,AddZeroClass.add_zero,logDeriv_apply]
    change -(deriv (fun w => P.eval w) (eulerPoint t)/P.eval (eulerPoint t)) =
      -(P.derivative.eval (eulerPoint t)/P.eval (eulerPoint t))
    rw [Polynomial.deriv]
  rw [hϕ,neg_add_eq_sub,norm_sub_rev]
  exact hcmp

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OneSidedRightEdgeError
