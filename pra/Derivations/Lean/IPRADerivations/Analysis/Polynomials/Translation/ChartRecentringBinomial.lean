import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.GaussianRadiusBounds
import IPRADerivations.Analysis.Polynomials.Translation.ChartWeights
import IPRADerivations.Analysis.Exponential.FiniteSeries.Products.GaussianScalarExponentialDiagonal
import IPRADerivations.Core.EvalTactics
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianFieldTactics
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.QSumTactics

/-! # The powers of `z = (4 + v)/8` in the coordinate `v`

For a Gaussian rational `v` the coefficient of `v^i` in `z^e` is the
guarded binomial weight `P(e,i) = C(e,i) 4^(e-i) / 8^e`.

* `chart_power_exact` expands the power through degree `e`. Apply the exponential
  diagonal identity at `v/8` and `1/2`, then multiply by `e!`. The natural identity
  `ChartWeights.denominator_factor` gives exactly the required coefficient.
* `chart_power` extends the row to any length greater than `e`, since the
  coefficients above the diagonal vanish.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.Analysis.ChartRecentringBinomial

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.Combinatorics.Vandermonde (gb_above)
open GaussianDominantPairAlgebra (radiusPoint radius_power subst_radiusPoint)
open GaussianRationalHorner (qadd qmul qzero subst_qmul subst_qadd)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalReciprocal (power subst_power)
open GaussianRationalPowerAlgebra (power_product)
open GaussianRationalFubini (row)
open GaussianRationalPolynomialExponential (inverseFactorial factorial_positive)
open GaussianScalarExponentialDiagonal (coefficient diagonal diagonal_at_sum term_at coefficient_congr)
open ChartWeights (chartNumerator subst_chartNumerator denominator_factor)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### Rational points -/

export GaussianRadiusBounds (radius_cross)

/-- The rational point with numerator zero is zero. -/
theorem radius_zero (B : PTm n) (hB : Γ ⊢[PRAAx] le one B) : Γ ⊢[PRAAx] radiusPoint zero B ≐ qzero :=
  GaussianRadiusBounds.zero_radius B hB

/-! ### The chart point and the chart weights -/

/-- The point `(1/8)(8/2 + v)` of the current chart. -/
def chartPoint (v : PTm n) : PTm n := qmul (radiusPoint one (num 8)) (qadd (radiusPoint (num 8) two) v)
ipra_subst chartPoint [subst_qmul,subst_qadd,subst_radiusPoint]

/-- The chart weight `P(e,i) = C(e,i) 4^(e-i) / 8^e`. -/
def chartWeight (e i : PTm n) : PTm n := radiusPoint (chartNumerator e i) (pw (num 8) e)
ipra_subst chartWeight [subst_radiusPoint,subst_chartNumerator]

/-- The matrix `(e,i,v) ↦ P(e,i) v^i`. -/
def chartMatrix : PTm 3 := qmul (chartWeight (var 0) (var 1)) (power (var 2) (var 1))

theorem chart_matrix_at (e i v : PTm n) :
    inst3 chartMatrix e i v = qmul (chartWeight e i) (power v i) := by
  ipra_eval [chartMatrix, subst_qmul, subst_chartWeight, subst_power]

/-- `(1/8)(8/2 + v) = v/8 + 1/2`. -/
theorem chart_point_split (v : PTm n) :
    Γ ⊢[PRAAx] chartPoint v ≐ qadd (qmul (radiusPoint one (num 8)) v) (radiusPoint one two) := by
  ipra_gauss_eq using [chartPoint, radiusPoint, GaussianDominantPairAlgebra.radiusNumerator]

/-- Above the diagonal the chart weight vanishes. -/
theorem chart_weight_above (e i : PTm n) (h : Γ ⊢[PRAAx] le (succ e) i) : Γ ⊢[PRAAx] chartWeight e i ≐ qzero := by
  unfold chartWeight chartNumerator; ipra_rw [gb_above h]
  exact GaussianRadiusBounds.zero_of_numerator (zero_mul _) (by ipra_pow_le)

/-! ### One summand of the binomial theorem -/

/-- `e! · (1/e!) X = X`. -/
theorem factorial_power (q e : PTm n) :
    Γ ⊢[PRAAx] qmul (radiusPoint (fact e) one) (coefficient q e) ≐ power q e := by
  ipra_gauss_eq with [factorial_positive (Γ := Γ) e]
    using [coefficient, inverseFactorial, radiusPoint, GaussianDominantPairAlgebra.radiusNumerator]

/-- The scalar part of one summand: `e! · (1/i!)(1/8^i) · (1/(e-i)!)(1/2^(e-i)) = P(e,i)`. -/
theorem chart_scalar (e i : PTm n) (hi : Γ ⊢[PRAAx] le i e) :
    Γ ⊢[PRAAx] qmul (radiusPoint (fact e) one)
      (qmul (qmul (inverseFactorial i) (radiusPoint (pw one i) (pw (num 8) i)))
        (qmul (inverseFactorial (monus e i)) (radiusPoint (pw one (monus e i)) (pw two (monus e i))))) ≐
      chartWeight e i := by
  let k := monus e i
  have fi := factorial_positive (Γ := Γ) i; have fk := factorial_positive (Γ := Γ) k
  have p8i : Γ ⊢[PRAAx] le one (pw (num 8) i) := by ipra_pow_le
  have p8e : Γ ⊢[PRAAx] le one (pw (num 8) e) := by ipra_pow_le
  have p2k : Γ ⊢[PRAAx] le one (pw two k) := by ipra_pow_le
  ipra_gauss_eq with [fi, fk, p8i, p8e, p2k, pw_base_one (Γ := Γ) i,
    pw_base_one (Γ := Γ) k, denominator_factor e i hi]
    using [chartWeight, inverseFactorial, radiusPoint, GaussianDominantPairAlgebra.radiusNumerator]

/-- One summand: `e! · ((v/8)^i/i!) · ((1/2)^(e-i)/(e-i)!) = P(e,i) v^i` for `i ≤ e`. -/
theorem chart_term (e i v : PTm n) (hi : Γ ⊢[PRAAx] le i e) :
    Γ ⊢[PRAAx] qmul (radiusPoint (fact e) one)
      (GaussianScalarExponentialDiagonal.term (qmul (radiusPoint one (num 8)) v) (radiusPoint one two) e i) ≐
      qmul (chartWeight e i) (power v i) := by
  have pu := (power_product (Γ := Γ) (radiusPoint one (num 8)) v i).eqTrans
    (qmul_congr (radius_power one (num 8) i (by ipra_pow_le : Γ ⊢[PRAAx] le one (num 8))) (.eqRefl _))
  have pw2 := radius_power (Γ := Γ) one two (monus e i) Common.one_le_two
  unfold GaussianScalarExponentialDiagonal.term coefficient
  ipra_rw [pu, pw2]
  ipra_gauss_eq with [chart_scalar e i hi]

/-! ### The binomial theorem in the chart coordinate -/

/-- `z^e = ∑_{i ≤ e} P(e,i) v^i`. -/
theorem chart_power_exact (e v : PTm n) :
    Γ ⊢[PRAAx] power (chartPoint v) e ≐ row chartMatrix e (succ e) v := by
  let u := qmul (radiusPoint one (num 8)) v; let w := radiusPoint (one : PTm n) two; let R := radiusPoint (fact e) one
  have diag : Γ ⊢[PRAAx] diagonal u w e ≐ coefficient (chartPoint v) e :=
    (diagonal_at_sum u w e).eqTrans (coefficient_congr (chart_point_split v).eqSymm (.eqRefl e))
  ipra_rw [(factorial_power (chartPoint v) e).eqSymm, diag.eqSymm]
  ipra_qsum_congr [hi] using [diagonal, R, u, w]
  rw [chart_matrix_at]
  exact (qmul_congr (.eqRefl _) (term_at _ _ _ _)).eqTrans
    (chart_term _ _ _ (Common.le_of_lt_succ hi))

/-- `z^e = ∑_{i < L} P(e,i) v^i` for every `L > e`. -/
theorem chart_power (e L v : PTm n) (hL : Γ ⊢[PRAAx] le (succ e) L) :
    Γ ⊢[PRAAx] power (chartPoint v) e ≐ row chartMatrix e L v := by
  refine (chart_power_exact e v).eqTrans (Prf.eqSymm ?_)
  ipra_qsum_cut from hL [hl]
  rw [chart_matrix_at]
  exact (qmul_congr (chart_weight_above _ _ (le_add_right _ _)) (.eqRefl _)).eqTrans
    (GaussianRationalSyntheticDivision.qmul_zero_left _)

#print axioms chart_power_exact
#print axioms chart_power

end LeanProofs.IPRA.Analysis.ChartRecentringBinomial
