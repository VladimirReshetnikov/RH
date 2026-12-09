import IPRADerivations.AnalyticNumberTheory.GRH.Completion.WideCapTruncation
import IPRADerivations.Analysis.Exponential.FiniteSeries.Products.GaussianScalarExponentialDiagonal
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianRationalMatrixFiniteSums
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianFieldTactics
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.QSumTactics

/-!
# The powers of the chart point `(4+v)/8` in the chart coordinate

Notation as in `WideCapTruncation`: `v` is the chart coordinate about the next centre and the
point of the current chart is `z = (1/8)(8/2 + v) = (4+v)/8` (`chartPoint`, written exactly as in
`WideCapOverlap.chartRecentring`). The chart weight of the pair `(e,i)` is

  `P(e,i) = C(e,i) 4^(e-i) / 8^e`                                           (`chartWeight`),

with the guarded binomial coefficient, so that `P(e,i) = 0` for `i > e` (`chart_weight_above`).
These are the weights of `c_e` in the recentred coefficient `r_i` of `WideCapTruncation.recentred`.
Proved here, as object derivations for free terms:

* `chart_power_exact`: `z^e = ∑_{i ≤ e} P(e,i) v^i` (the binomial theorem in the chart
  coordinate). It is read off the exponential form of the binomial theorem,
  `GaussianScalarExponentialDiagonal.diagonal_at_sum`, at `z = v/8 + 1/2`: the summand
  `e! · (v/8)^i/i! · (1/2)^(e-i)/(e-i)!` is `P(e,i) v^i` because `e! = i! (e-i)! C(e,i)` and
  `8^e = 8^i 4^(e-i) 2^(e-i)` (`chart_term`);
* `chart_power`: the same sum over any longer range `i < L` with `e < L`, the extra summands being
  zero (`row chartMatrix e L v`, a row of the matrix `chartMatrix (e,i,v) = P(e,i) v^i`).

Not proved here: nothing is assumed; the module has no hypotheses beyond the order relations
displayed in each statement.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.ChartRecentringBinomial

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.Combinatorics.Vandermonde (gb gb_above)
open LeanProofs.IPRA.Combinatorics.Binomial (binom)
open LeanProofs.IPRA.Combinatorics.BinomialIdentities (binom_eq)
open LeanProofs.IPRA.Combinatorics.Stirling (gle_of_le)
open GaussianDominantPairAlgebra (radiusPoint radius_represents radius_congr radius_multiply radius_power
  subst_radiusPoint)
open GaussianRationalHorner (qadd qmul canonical qzero ofGaussian_canonical qmul_canonical subst_qmul subst_qadd)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr)
open GaussianRationalReciprocal (power power_canonical subst_power)
open GaussianRationalPowerAlgebra (qmul_commutative power_product swap_last)
open GaussianReciprocalHorner (qmul_associative qmul_one_right qadd_commutative qadd_zero_right)
open GaussianRationalFiniteSum (sum sum_canonical sum_multiply multiplyBody
  termsEqual subst_termsEqual)
open GaussianRationalFubini (row rowBody row_entry subst_row zero_body_sum)
open GaussianRationalFiniteProduct (offset_at)
open GaussianRationalPolynomialExponential (inverseFactorial factorial_positive)
open GaussianScalarExponentialDiagonal (coefficient diagonal diagonal_at_sum termBody term_at coefficient_congr)
open WideCapTruncation (chartNumerator subst_chartNumerator)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (Q.mk Γ t)

/-! ### Rational points -/

/-- Two rational points are equal when their cross products are. -/
theorem radius_cross {A B C D : PTm n} (hB : Γ ⊢[PRAAx] le one B) (hD : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] A*D ≐ C*B) : Γ ⊢[PRAAx] radiusPoint A B ≐ radiusPoint C D := by
  ipra_gauss_eq with [hB, hD, h] using [radiusPoint, GaussianDominantPairAlgebra.radiusNumerator]

/-- The rational point with numerator zero is zero. -/
theorem radius_zero (B : PTm n) (hB : Γ ⊢[PRAAx] le one B) : Γ ⊢[PRAAx] radiusPoint zero B ≐ qzero := by
  ipra_gauss_eq with [hB] using [radiusPoint, GaussianDominantPairAlgebra.radiusNumerator]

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
  simp only [chartMatrix,inst3,subst_qmul,subst_chartWeight,subst_power,Syn.subst_var,Matrix.cons_val_zero,
    Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]

/-- `(1/8)(8/2 + v) = v/8 + 1/2`. -/
theorem chart_point_split (v : PTm n) :
    Γ ⊢[PRAAx] chartPoint v ≐ qadd (qmul (radiusPoint one (num 8)) v) (radiusPoint one two) := by
  ipra_gauss_eq using [chartPoint, radiusPoint, GaussianDominantPairAlgebra.radiusNumerator]

/-- Above the diagonal the chart weight vanishes. -/
theorem chart_weight_above (e i : PTm n) (h : Γ ⊢[PRAAx] le (succ e) i) : Γ ⊢[PRAAx] chartWeight e i ≐ qzero := by
  unfold chartWeight chartNumerator; ipra_rw [gb_above h]
  exact (radius_congr (zero_mul _) (.eqRefl _)).eqTrans (radius_zero _ (by ipra_pow_le))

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
  have fi := factorial_positive (Γ := Γ) i
  have fk := factorial_positive (Γ := Γ) k
  have p8i : Γ ⊢[PRAAx] le one (pw (num 8) i) := by ipra_pow_le
  have p8e : Γ ⊢[PRAAx] le one (pw (num 8) e) := by ipra_pow_le
  have p2k : Γ ⊢[PRAAx] le one (pw two k) := by ipra_pow_le
  have hF := binom_eq hi
  have hC : Γ ⊢[PRAAx] chartNumerator e i ≐ binom e i*pw (num 4) k := by
    unfold chartNumerator; exact congrMul ((congrMul (gle_of_le hi) (.eqRefl _)).eqTrans (one_mul _)) (.eqRefl _)
  have h8 : Γ ⊢[PRAAx] pw (num 8) e ≐ pw (num 8) i*(pw (num 4) k*pw two k) := by
    ipra_pow_eq with [eq_add_of_le hi]
  ipra_gauss_eq with [fi, fk, p8i, p8e, p2k, Order.pw_one_base (Γ := Γ) i,
    Order.pw_one_base (Γ := Γ) k, hF, hC, h8]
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
  exact ((qmul_congr (.eqRefl _) ((qmul_congr (qmul_associative _ _ _).eqSymm (.eqRefl _)).eqTrans
    (swap_last _ _ _))).eqTrans (qmul_associative _ _ _).eqSymm).eqTrans
    (qmul_congr (chart_scalar e i hi) (.eqRefl _))

/-! ### The binomial theorem in the chart coordinate -/

/-- The data of the scaled diagonal sum. -/
def chartData (e v : PTm n) : PTm n :=
  pairT (radiusPoint (fact e) one)
    (GaussianScalarExponentialDiagonal.data (qmul (radiusPoint one (num 8)) v) (radiusPoint one two) e)
ipra_subst chartData [subst_radiusPoint,GaussianScalarExponentialDiagonal.subst_data,subst_qmul,fact]

theorem chart_entry (e v i : PTm n) (hi : Γ ⊢[PRAAx] lt i (succ e)) :
    Γ ⊢[PRAAx] inst2 (multiplyBody termBody) i (chartData e v) ≐
      inst3 chartMatrix (fstT (pairT e v)) i (sndT (pairT e v)) := by
  have right := congrInst3 chartMatrix (fst_pair (Γ := Γ) e v) (.eqRefl i) (snd_pair e v)
  have read : Γ ⊢[PRAAx] inst3 chartMatrix e i v ≐ qmul (chartWeight e i) (power v i) := by
    rw [chart_matrix_at]; exact .eqRefl _
  exact (GaussianRationalFiniteSum.multiply_body_at _ _ _ _).eqTrans
    ((qmul_congr (.eqRefl _) (term_at _ _ _ _)).eqTrans ((chart_term e i v (Common.le_of_lt_succ hi)).eqTrans
      (read.eqSymm.eqTrans right.eqSymm)))

/-- `z^e = ∑_{i ≤ e} P(e,i) v^i`. -/
theorem chart_power_exact (e v : PTm n) :
    Γ ⊢[PRAAx] power (chartPoint v) e ≐ row chartMatrix e (succ e) v := by
  let u := qmul (radiusPoint one (num 8)) v
  let w := radiusPoint (one : PTm n) two
  let R := radiusPoint (fact e) one
  have diag : Γ ⊢[PRAAx] diagonal u w e ≐ coefficient (chartPoint v) e :=
    (diagonal_at_sum u w e).eqTrans (coefficient_congr (chart_point_split v).eqSymm (.eqRefl e))
  have entries : Γ ⊢[PRAAx] termsEqual (multiplyBody termBody) (rowBody chartMatrix) (succ e) (chartData e v)
      (pairT e v) := by
    unfold termsEqual
    ipra_enter [hi] using [subst_chartData,subst_pairT,Syn.subst_shift,Syn.shift_subst]
    exact chart_entry _ _ (var 0) hi
  exact (factorial_power (chartPoint v) e).eqSymm.eqTrans ((qmul_congr (.eqRefl R) diag.eqSymm).eqTrans
    ((sum_multiply termBody R (succ e) (GaussianScalarExponentialDiagonal.data u w e)).eqSymm.eqTrans
      (GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ entries)))

theorem chart_zero_entry (e v l : PTm n) :
    Γ ⊢[PRAAx] inst2 (offB (rowBody chartMatrix)) l (pairT (succ e) (pairT e v)) ≐ inst2 (qzero : PTm 2) l v := by
  have z : inst2 (qzero : PTm 2) l v = qzero := by simp [inst2,GaussianRationalHorner.subst_qzero]
  rw [z]
  have right := row_entry (Γ := Γ) chartMatrix e (succ e+l) v
  rw [chart_matrix_at] at right
  exact (offset_at _ _ _ _).eqTrans (right.eqTrans ((qmul_congr (chart_weight_above e _ (le_add_right _ _))
    (.eqRefl _)).eqTrans (GaussianRationalSyntheticDivision.qmul_zero_left _)))

/-- `z^e = ∑_{i < L} P(e,i) v^i` for every `L > e`. -/
theorem chart_power (e L v : PTm n) (hL : Γ ⊢[PRAAx] le (succ e) L) :
    Γ ⊢[PRAAx] power (chartPoint v) e ≐ row chartMatrix e L v := by
  let K := monus L (succ e)
  have tail : Γ ⊢[PRAAx] sum (offB (rowBody chartMatrix)) K (pairT (succ e) (pairT e v)) ≐ qzero := by
    refine (GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_).eqTrans (zero_body_sum K v)
    unfold termsEqual; ipra_enter [hl] using [subst_pairT,Syn.subst_shift,Syn.shift_subst]
    exact chart_zero_entry _ _ (var 0)
  have split := GaussianRationalMatrixFiniteSums.sum_split (Γ := Γ) (rowBody chartMatrix) (succ e) K (pairT e v)
  exact (chart_power_exact e v).eqTrans ((GaussianRationalFiniteSum.sum_index_congr _ (eq_add_of_le hL) (.eqRefl _)).eqTrans
    (split.eqTrans ((qadd_congr (.eqRefl _) tail).eqTrans (qadd_zero_right _ (sum_canonical _ _ _))))).eqSymm

#print axioms chart_power_exact
#print axioms chart_power

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.ChartRecentringBinomial
