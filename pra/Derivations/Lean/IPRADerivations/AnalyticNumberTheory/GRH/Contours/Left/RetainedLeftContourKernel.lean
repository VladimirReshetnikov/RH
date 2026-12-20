import IPRADerivations.Analysis.Complex.Contours.OneSidedVerticalKernel
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Horizontal.RetainedHorizontalContourKernelReading

/-! # Reading the sampled kernel weights on the left edge -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedLeftContourKernel

open Complex
open OneSidedHorizontalError (smoothingKernel)

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue)
open StandardArithmetic (eval_zero)
open StandardGaussian (readGaussian)
open ComplexPhaseReading (read_qmul)
open ComplexQuarticTableReading (imaginaryArgument)
open GaussianRationalHorner (qmul)
open RetainedRightContourRootSum (contourStep)
open RetainedHorizontalContourGeometry (point)
open RetainedHorizontalContourKernel (kernel)
open RetainedHorizontalContourKernelReading (horizontalPoint read_point kernel_error_of_real_lower)

variable {n : ℕ}

/-- The upward cell weight for the left side, using the existing kernel
sample at real numerator `L` and signed height numerator `j−U`. -/
def rowWeight (p y h S L U j : PTm n) : PTm n := qmul (contourStep S) (kernel p y h L S j U)

ipra_subst rowWeight

private theorem read_step (S : PTm n) (e : Fin n → ℕ) (hS : 0 < termValue S e) :
    readGaussian (contourStep S) e = Complex.I/(termValue S e : ℂ) := by
  change readGaussian (point zero S one zero) e = _
  rw [read_point _ _ _ _ _ hS,eval_zero,show termValue (one : PTm n) e = 1 from rfl]
  apply Complex.ext <;> simp [horizontalPoint,imaginaryArgument,Complex.div_re,Complex.div_im]

/-- The same pointwise dyadic sample error holds after multiplication
by the exact differential `i/S`. -/
theorem row_weight_error (p y h S L U j : PTm n) (e : Fin n → ℕ)
    (hy : 0 < termValue y e) (hh : 0 < termValue h e) (hS : 0 < termValue S e)
    (hL : termValue L e ≤ 2*termValue S e) (hc : (1 : ℝ)/4 ≤ (termValue L e : ℝ)/termValue S e) :
    let z := horizontalPoint (termValue L e) (termValue S e) (termValue j e) (termValue U e)
    let Y := termValue y e+termValue h e
    ‖(Complex.I/(termValue S e : ℂ))*smoothingKernel (termValue y e) Y (termValue h e) z-
      readGaussian (rowWeight p y h S L U j) e‖ ≤
      8*((Y : ℝ)^3+(termValue y e : ℝ)^3)/((termValue h e : ℝ)*termValue S e*(2 : ℝ)^(termValue p e)) := by
  have err := kernel_error_of_real_lower p y h L S j U e hy hh hS hL hc
  dsimp only
  rw [rowWeight,read_qmul,read_step _ _ hS,← mul_sub,norm_mul,norm_div,Complex.norm_I,Complex.norm_natCast]
  exact (mul_le_mul_of_nonneg_left err (by positivity)).trans_eq (by ring)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedLeftContourKernel
