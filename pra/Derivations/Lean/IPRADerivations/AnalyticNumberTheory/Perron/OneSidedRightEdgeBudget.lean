import IPRADerivations.AnalyticNumberTheory.Perron.OneSidedPrimeAverage
import IPRADerivations.Foundations.StandardModel.StandardBinaryLength

/-!
# Binary precision for the smoothed Euler integral

The natural value of the strict binary length makes the integrated
pointwise error smaller than one throughout the prescribed height range.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OneSidedRightEdgeError

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue)
open LeanProofs.IPRA.Foundations.StrictBinaryLength (strictBinaryLength read_strictBinaryLength)
open StandardArithmetic (eval_mul eval_pw eval_succ eval_two)
open OneSidedPerronInversion (eulerPoint eulerPoint_re)
open OneSidedHorizontalError (smoothingKernel)
open scoped Interval

/-- The quadratic kernel bound from its averaged power formula. -/
theorem kernel_norm_right {y Y h : ℝ} (hy : 0 < y) (hh : 0 < h) (hY : Y = y+h) (t : ℝ) :
    ‖smoothingKernel y Y h (eulerPoint t)‖ ≤ Y^2 :=
  OneSidedHorizontalError.norm_smoothingKernel_le_right hy hh hY (eulerPoint_re t)

variable {n : ℕ}

/-- Choose the number of comparison bits from the exact height and kernel budget. -/
def rightErrorStage (J Y : PTm n) : PTm n := strictBinaryLength (two*(succ J)*pw Y two)

theorem read_rightErrorStage (J Y : PTm n) (e : Fin n → ℕ) :
    termValue (rightErrorStage J Y) e =
      (Nat.log 2 (2*(termValue J e+1)*(termValue Y e)^2)).succ := by
  rw [rightErrorStage, read_strictBinaryLength, eval_mul, eval_mul, eval_two, eval_succ, eval_pw, eval_two]

/-- The binary precision bounds the area under the uniform error
envelope on any segment ending below the chosen height ceiling. -/
theorem right_error_payment (J Y : PTm n) (e : Fin n → ℕ) {T : ℝ}
    (hTJ : T ≤ (termValue J e : ℝ)+1) :
    (1/2 : ℝ)^(termValue (rightErrorStage J Y) e)*(termValue Y e : ℝ)^2*(2*T) < 1 := by
  rw [one_div, inv_pow, inv_mul_eq_div, div_mul_eq_mul_div, div_lt_one (by positivity)]
  rw [_root_.mul_comm ((termValue Y e : ℝ)^2), read_rightErrorStage]
  calc
    _ ≤ 2*((termValue J e : ℝ)+1)*(termValue Y e : ℝ)^2 := by gcongr
    _ < _ := by
      exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1 < (2 : ℕ))
        (2*(termValue J e+1)*(termValue Y e)^2)

/-- A uniform pointwise comparison at the literal right-edge stage pays
for the corresponding smoothed integral with error strictly below one. -/
theorem right_error_of_pointwise (J Y : PTm n) (e : Fin n → ℕ) {y h T : ℝ}
    (hy : 0 < y) (hh : 0 < h) (hY : (termValue Y e : ℝ) = y+h)
    (hT : 0 ≤ T) (hTJ : T ≤ (termValue J e : ℝ)+1) (g : ℂ → ℂ)
    (hg : ∀ t : ℝ, |t| ≤ T → ‖g (eulerPoint t)‖ ≤
      (1/2 : ℝ)^(termValue (rightErrorStage J Y) e)) :
    ‖∫ t in -T..T, g (eulerPoint t)*smoothingKernel y (termValue Y e) h (eulerPoint t)‖ < 1 :=
  (OneSidedPrimeAverage.norm_euler_weighted_integral_le hy hh hY hT
    (fun t => g (eulerPoint t)) hg).trans_lt (right_error_payment J Y e hTJ)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OneSidedRightEdgeError
