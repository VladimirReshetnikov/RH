import IPRADerivations.AnalyticNumberTheory.Perron.OneSidedReportScale
import IPRADerivations.Foundations.StandardModel.StandardBinaryLength
import IPRADerivations.Foundations.StandardModel.StandardEuclideanReading
import IPRADerivations.Foundations.StandardModel.StandardIntegerReading

/-!
# Executable terms for the report scales

The binary length and ceiling square root are computed by the existing
natural algorithms. The resulting terms read as the exact analytic report
parameters at every valuation.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OneSidedReportScaleTerms

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue)
open LeanProofs.IPRA.Foundations.StandardNumeralEvaluation (eval_num)
open StandardArithmetic (eval_add eval_mul eval_monus eval_two eval_pw)
open StandardEuclideanReading (eval_eqb)
open LeanProofs.IPRA.Foundations.StandardIntegerReading (eval_isqrt)
open LeanProofs.IPRA.Foundations.StrictBinaryLength (strictBinaryLength read_strictBinaryLength)
open OneSidedReportScale (reportL reportH reportJ)

variable {n : ℕ}

/-- The report binary length at the input cutoff. -/
def reportLT (x : PTm n) : PTm n := strictBinaryLength (two * x)

/-- The floor root, raised by one exactly when the input is not a square. -/
def reportHT (y : PTm n) : PTm n :=
  let s := isqrt y
  s + monus one (eqb (s * s) y)

/-- The report contour height, evaluated using natural arithmetic. -/
def reportJT (q y : PTm n) : PTm n :=
  let H := reportHT y
  H + num 10 + pw (num 10) (num 6) * pw (q + num 20) two * pw (y + H + one) (num 3)

ipra_subst reportLT [Foundations.StrictBinaryLength.subst_strictBinaryLength]
ipra_subst reportHT [isqrt, subst_ap1, subst_eqb]
ipra_subst reportJT [subst_reportHT, pw, subst_ap2, LeanProofs.IPRA.PTm.subst_num]

theorem read_reportLT (x : PTm n) (e : Fin n → ℕ) :
    termValue (reportLT x) e = reportL (termValue x e) := by
  simp only [reportLT, reportL, read_strictBinaryLength, eval_mul, eval_two]

private theorem reportH_eq_root_adjustment (y : ℕ) :
    reportH y = y.sqrt + (1 - if y.sqrt * y.sqrt = y then 1 else 0) := by
  by_cases h : y.sqrt * y.sqrt = y
  · have hs : (y : ℝ) = (y.sqrt : ℝ) ^ 2 := by
      exact_mod_cast (show y = y.sqrt ^ 2 by simpa only [pow_two] using h.symm)
    rw [reportH, hs, Real.sqrt_sq (Nat.cast_nonneg _), Nat.ceil_natCast, ite_eq_left h,
      Nat.sub_self, Nat.add_zero]
  · rw [reportH, ite_eq_right h, Nat.sub_zero]
    refine Nat.le_antisymm ?_ ?_
    · simpa only [Real.nat_floor_real_sqrt_eq_nat_sqrt] using
        Nat.ceil_le_floor_add_one (Real.sqrt (y : ℝ))
    · apply Nat.add_one_le_ceil_iff.mpr
      apply Real.lt_sqrt_of_sq_lt
      rw [sq]
      exact_mod_cast lt_of_le_of_ne (Nat.sqrt_le y) h

theorem read_reportHT (y : PTm n) (e : Fin n → ℕ) :
    termValue (reportHT y) e = reportH (termValue y e) := by
  simp only [reportHT, eval_add, eval_mul, eval_monus, eval_eqb, eval_isqrt,
    reportH_eq_root_adjustment]
  rfl

theorem read_reportJT (q y : PTm n) (e : Fin n → ℕ) :
    termValue (reportJT q y) e = reportJ (termValue q e) (termValue y e) := by
  simp only [reportJT, reportJ, eval_add, eval_mul, eval_pw, eval_num, eval_two, read_reportHT]
  rfl

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OneSidedReportScaleTerms
