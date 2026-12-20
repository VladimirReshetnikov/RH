import IPRADerivations.Analysis.Exponential.ComplexExponentialTaylor
import IPRADerivations.Analysis.Exponential.Estimates.GaussianRationalExponentialTail
import IPRADerivations.Analysis.Names.Order.GaussianFastValueCut
import IPRADerivations.Analysis.RationalArithmetic.StandardModel.StandardGaussianFiniteFolds

/-!
# Standard-model interpretation of Gaussian rational exponentials

The primitive-recursive scalar sum reads as a finite complex Taylor sum.
Its cutoff therefore has the error bound for that same Taylor prefix.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.StandardGaussianExponential

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue)
open StandardArithmetic StandardGaussian
open StandardGaussianFiniteFolds (eval_numeral read_eq_of_value_eq read_sum)
open GaussianRationalReciprocal (power)
open GaussianRationalPolynomialExponential (inverseFactorial scalarSum scalar_body_at)
open GaussianRationalL1 (raw_den_positive)
open scoped BigOperators

variable {k : Nat}

theorem read_recode (q : PTm k) (e : Fin k → Nat) :
    readGaussian (GaussianFastValueCut.recode q) e = readGaussian q e :=
  (read_code_fraction _ _ _ e (GaussianFastValueCut.recode_represents q)
    (raw_den_positive q)).trans (read_raw q e).symm

theorem read_power (q j : PTm k) (e : Fin k → Nat) :
    readGaussian (power q j) e = readGaussian q e ^ termValue j e := by
  have numeral (n : Nat) : readGaussian (power q (num n)) e = readGaussian q e ^ n := by
    induction n with
    | zero =>
        rw [num, readGaussian_congr e (GaussianRationalReciprocal.power_zero q), pow_zero]
        exact read_qone e
    | succ n ih =>
        rw [num, readGaussian_congr e (GaussianRationalReciprocal.power_succ q (num n)),
          read_qmul, ih, pow_succ]
  refine (read_eq_of_value_eq e ?_).trans (numeral (termValue j e))
  simp only [power, eval_ap2, eval_numeral]

private theorem read_inverseFactorial (j : PTm k) (e : Fin k → Nat) :
    readGaussian (inverseFactorial j) e = (1 : ℂ) / ((termValue j e).factorial : ℂ) := by
  rw [inverseFactorial, ComplexLogarithmRemainder.oneCode,
    read_ofGaussian _ _ _ e (GaussianRationalPolynomialExponential.factorial_positive _),
    readInteger_nat, readInteger_nat, eval_factF, eval_zero, Nat.cast_zero, _root_.zero_div]
  apply Complex.ext <;> simp [one]

/-- The original finite Gaussian exponential evaluates to the corresponding complex Taylor sum. -/
theorem read_scalarSum (q j : PTm k) (e : Fin k → Nat) :
    readGaussian (scalarSum q j) e = ∑ i ∈ Finset.range (termValue j e + 1),
      readGaussian q e ^ i / (i.factorial : ℂ) := by
  rw [scalarSum, read_sum, eval_succ]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [scalar_body_at, read_qmul, read_inverseFactorial, read_power, eval_numeral,
    one_div, div_eq_mul_inv, _root_.mul_comm]

theorem eval_lastIndex_succ (B p : PTm k) (e : Fin k → Nat) :
    termValue (succ (GaussianRationalExponentialTail.lastIndex B p)) e =
      2*termValue B e+2*(termValue B e)^2+termValue p e+4 := by
  rw [StandardArithmetic.eval_eq e (GaussianRationalExponentialTail.last_successor B p)]
  simp only [GaussianRationalExponentialTail.cutoff, ExponentialTail.Nt, eval_add, eval_mul, eval_succ]
  ring

/-- The literal Gaussian rational exponential cutoff reaches its specified
precision at every valuation where the argument norm is bounded by `B`. -/
theorem read_scalar_cutoff_error (z B p : PTm k) (e : Fin k → Nat)
    (hz : ‖readGaussian z e‖ ≤ termValue B e) :
    ‖Complex.exp (readGaussian z e) -
      readGaussian (scalarSum z (GaussianRationalExponentialTail.lastIndex B p)) e‖ ≤
        (1/2 : ℝ)^(termValue p e+3) := by
  rw [read_scalarSum, ← eval_succ, eval_lastIndex_succ]
  exact ComplexExponentialTaylor.norm_exp_sub_taylor_cutoff_le _ _ hz

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.StandardGaussianExponential
