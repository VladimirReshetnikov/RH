import IPRADerivations.AnalyticNumberTheory.GRH.Completion.WideCapTruncation
import IPRADerivations.Analysis.Exponential.FiniteSeries.Products.GaussianScalarExponentialDiagonal
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianRationalMatrixFiniteSums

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
  have hBD := GaussianRationalHorner.positive_product _ _ hB hD
  have left := GaussianRationalHorner.represents_rescale (radiusPoint A B) _ B D (radius_represents A B hB)
  have right := GaussianRationalHorner.represents_rescale (radiusPoint C D) _ D B (radius_represents C D hD)
  refine GaussianRationalHorner.canonical_unique _ _ _ (B*D) (ofGaussian_canonical _ _ hB)
    (ofGaussian_canonical _ _ hD) hBD ?_ (GaussianRationalHorner.represents_congr (.eqRefl _)
      (GaussianRootAlgebra.equal_refl _) (mul_comm D B) right)
  refine GaussianRationalHorner.represents_congr (.eqRefl _) ?_ (.eqRefl _) left
  apply GaussianRootAlgebra.equal_of_values
  all_goals simp only [GaussianDominantPairAlgebra.radiusNumerator,GaussianRootAlgebra.re_scale,
    GaussianRootAlgebra.im_scale,ComplexLogarithmRemainder.eval_re_code,ComplexLogarithmRemainder.eval_im_code,
    ZT.toZ_ofNat]
  all_goals first | ipra_lc | ipra_lc natEq h

/-- The rational point with numerator zero is zero. -/
theorem radius_zero (B : PTm n) (hB : Γ ⊢[PRAAx] le one B) : Γ ⊢[PRAAx] radiusPoint zero B ≐ qzero :=
  radius_cross (C := zero) (D := one) hB (le_refl one) (by ipra_ring)

private theorem eight_positive : Γ ⊢[PRAAx] le one (num 8 : PTm n) := le_of_eq_add (d := num 7) (by ipra_ring)

private theorem power_eight_positive (e : PTm n) : Γ ⊢[PRAAx] le one (pw (num 8) e) :=
  GaussianPolynomialPerturbation.power_positive _ e eight_positive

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
  have half : Γ ⊢[PRAAx] qmul (radiusPoint one (num 8)) (radiusPoint (num 8) two) ≐ radiusPoint one two :=
    (radius_multiply _ _ _ _ eight_positive Common.one_le_two).eqTrans
      (radius_cross (GaussianRationalHorner.positive_product _ _ eight_positive Common.one_le_two)
        Common.one_le_two (by ipra_ring))
  exact (GaussianRationalCoefficientScaling.qmul_add _ _ _).eqTrans
    ((qadd_congr half (.eqRefl _)).eqTrans (qadd_commutative _ _))

/-- Above the diagonal the chart weight vanishes. -/
theorem chart_weight_above (e i : PTm n) (h : Γ ⊢[PRAAx] le (succ e) i) : Γ ⊢[PRAAx] chartWeight e i ≐ qzero := by
  have num0 : Γ ⊢[PRAAx] chartNumerator e i ≐ zero := by
    unfold chartNumerator
    exact (congrMul (gb_above h) (.eqRefl _)).eqTrans (zero_mul _)
  exact (radius_congr num0 (.eqRefl _)).eqTrans (radius_zero _ (power_eight_positive e))

/-! ### One summand of the binomial theorem -/

/-- `e! · (1/e!) X = X`. -/
theorem factorial_power (q e : PTm n) :
    Γ ⊢[PRAAx] qmul (radiusPoint (fact e) one) (coefficient q e) ≐ power q e := by
  have hf := factorial_positive (Γ := Γ) e
  have unit : Γ ⊢[PRAAx] qmul (radiusPoint (fact e) one) (inverseFactorial e) ≐ radiusPoint one one :=
    (radius_multiply (fact e) one one (fact e) (le_refl one) hf).eqTrans
      (radius_cross (GaussianRationalHorner.positive_product _ _ (le_refl one) hf) (le_refl one) (by ipra_ring))
  unfold coefficient
  exact (qmul_associative _ _ _).eqSymm.eqTrans ((qmul_congr unit (.eqRefl _)).eqTrans
    ((qmul_commutative _ _).eqTrans (qmul_one_right _ (power_canonical _ _))))

/-- The scalar part of one summand: `e! · (1/i!)(1/8^i) · (1/(e-i)!)(1/2^(e-i)) = P(e,i)`. -/
theorem chart_scalar (e i : PTm n) (hi : Γ ⊢[PRAAx] le i e) :
    Γ ⊢[PRAAx] qmul (radiusPoint (fact e) one)
      (qmul (qmul (inverseFactorial i) (radiusPoint (pw one i) (pw (num 8) i)))
        (qmul (inverseFactorial (monus e i)) (radiusPoint (pw one (monus e i)) (pw two (monus e i))))) ≐
      chartWeight e i := by
  unfold chartWeight
  let k := monus e i
  have fi := factorial_positive (Γ := Γ) i
  have fk := factorial_positive (Γ := Γ) k
  have p8 := power_eight_positive (Γ := Γ) i
  have p2 : Γ ⊢[PRAAx] le one (pw two k) := GaussianPolynomialPerturbation.power_positive _ k Common.one_le_two
  have d1 := GaussianRationalHorner.positive_product _ _ fi p8
  have d2 := GaussianRationalHorner.positive_product _ _ fk p2
  have d12 := GaussianRationalHorner.positive_product _ _ d1 d2
  have m1 : Γ ⊢[PRAAx] qmul (inverseFactorial i) (radiusPoint (pw one i) (pw (num 8) i)) ≐
      radiusPoint (one*pw one i) (fact i*pw (num 8) i) := radius_multiply one (fact i) _ _ fi p8
  have m2 : Γ ⊢[PRAAx] qmul (inverseFactorial k) (radiusPoint (pw one k) (pw two k)) ≐
      radiusPoint (one*pw one k) (fact k*pw two k) := radius_multiply one (fact k) _ _ fk p2
  have m12 := (qmul_congr m1 m2).eqTrans (radius_multiply _ _ _ _ d1 d2)
  have m := (qmul_congr (.eqRefl (radiusPoint (fact e) one)) m12).eqTrans
    (radius_multiply _ _ _ _ (le_refl one) d12)
  refine m.eqTrans (radius_cross (GaussianRationalHorner.positive_product _ _ (le_refl one) d12)
    (power_eight_positive e) ?_)
  have hF : Γ ⊢[PRAAx] fact e ≐ fact i*fact k*binom e i := binom_eq hi
  have hC : Γ ⊢[PRAAx] chartNumerator e i ≐ binom e i*pw (num 4) k := by
    unfold chartNumerator
    exact congrMul ((congrMul (gle_of_le hi) (.eqRefl _)).eqTrans (one_mul _)) (.eqRefl _)
  have h8 : Γ ⊢[PRAAx] pw (num 8) e ≐ pw (num 8) i*pw (num 8) k :=
    (congrAp2 powF (eq_add_of_le hi) (.eqRefl _)).eqTrans (pw_add _ _ _)
  have hK : Γ ⊢[PRAAx] pw (num 8) k ≐ pw (num 4) k*pw two k :=
    (congrAp2 powF (.eqRefl k) (by ipra_ring : Γ ⊢[PRAAx] (num 8 : PTm n) ≐ num 4*two)).eqTrans
      (pw_mul_bases (num 4) two k)
  have h1i : Γ ⊢[PRAAx] pw one i ≐ one := Order.pw_one_base i
  have h1k : Γ ⊢[PRAAx] pw one k ≐ one := Order.pw_one_base k
  ipra_lc 𝔞(pw (num 8) e)*𝔞(fact e)*𝔞(pw one k)*natEq h1i + 𝔞(pw (num 8) e)*𝔞(fact e)*natEq h1k +
    𝔞(fact e)*natEq h8 + 𝔞(pw (num 8) i)*𝔞(fact e)*natEq hK +
    𝔞(pw (num 8) i)*𝔞(pw (num 4) k)*𝔞(pw two k)*natEq hF -
    𝔞(fact i)*𝔞(pw (num 8) i)*𝔞(fact k)*𝔞(pw two k)*natEq hC

/-- One summand: `e! · ((v/8)^i/i!) · ((1/2)^(e-i)/(e-i)!) = P(e,i) v^i` for `i ≤ e`. -/
theorem chart_term (e i v : PTm n) (hi : Γ ⊢[PRAAx] le i e) :
    Γ ⊢[PRAAx] qmul (radiusPoint (fact e) one)
      (GaussianScalarExponentialDiagonal.term (qmul (radiusPoint one (num 8)) v) (radiusPoint one two) e i) ≐
      qmul (chartWeight e i) (power v i) := by
  let k := monus e i
  let V := power v i
  let R := radiusPoint (fact e) one
  let F1 := inverseFactorial i
  let Q1 := radiusPoint (pw one i) (pw (num 8) i)
  let G := qmul (inverseFactorial k) (radiusPoint (pw one k) (pw two k))
  have pu : Γ ⊢[PRAAx] power (qmul (radiusPoint one (num 8)) v) i ≐ qmul Q1 V :=
    (power_product _ _ i).eqTrans (qmul_congr (radius_power one (num 8) i eight_positive) (.eqRefl _))
  have pw2 : Γ ⊢[PRAAx] power (radiusPoint one two) k ≐ radiusPoint (pw one k) (pw two k) :=
    radius_power one two k Common.one_le_two
  have read : Γ ⊢[PRAAx]
      GaussianScalarExponentialDiagonal.term (qmul (radiusPoint one (num 8)) v) (radiusPoint one two) e i ≐
      qmul (qmul F1 (qmul Q1 V)) G := by
    unfold GaussianScalarExponentialDiagonal.term coefficient
    exact qmul_congr (qmul_congr (.eqRefl _) pu) (qmul_congr (.eqRefl _) pw2)
  have s1 : Γ ⊢[PRAAx] qmul (qmul F1 (qmul Q1 V)) G ≐ qmul (qmul (qmul F1 Q1) G) V :=
    (qmul_congr (qmul_associative F1 Q1 V).eqSymm (.eqRefl G)).eqTrans (swap_last _ _ _)
  have s2 : Γ ⊢[PRAAx] qmul R (qmul (qmul (qmul F1 Q1) G) V) ≐ qmul (qmul R (qmul (qmul F1 Q1) G)) V :=
    (qmul_associative _ _ _).eqSymm
  exact (qmul_congr (.eqRefl R) (read.eqTrans s1)).eqTrans
    (s2.eqTrans (qmul_congr (chart_scalar e i hi) (.eqRefl V)))

/-! ### The binomial theorem in the chart coordinate -/

/-- The data of the scaled diagonal sum. -/
def chartData (e v : PTm n) : PTm n :=
  pairT (radiusPoint (fact e) one)
    (GaussianScalarExponentialDiagonal.data (qmul (radiusPoint one (num 8)) v) (radiusPoint one two) e)
ipra_subst chartData [subst_radiusPoint,GaussianScalarExponentialDiagonal.subst_data,subst_qmul,fact]

theorem chart_entry (e v i : PTm n) (hi : Γ ⊢[PRAAx] lt i (succ e)) :
    Γ ⊢[PRAAx] inst2 (multiplyBody termBody) i (chartData e v) ≐
      inst3 chartMatrix (fstT (pairT e v)) i (sndT (pairT e v)) := by
  have hie : Γ ⊢[PRAAx] le i e := Common.le_of_lt_succ hi
  have right : Γ ⊢[PRAAx] inst3 chartMatrix (fstT (pairT e v)) i (sndT (pairT e v)) ≐ inst3 chartMatrix e i v :=
    congrInst3 chartMatrix (fst_pair e v) (.eqRefl i) (snd_pair e v)
  have read : Γ ⊢[PRAAx] inst3 chartMatrix e i v ≐ qmul (chartWeight e i) (power v i) := by
    rw [chart_matrix_at]; exact .eqRefl _
  exact (GaussianRationalFiniteSum.multiply_body_at _ _ _ _).eqTrans
    ((qmul_congr (.eqRefl _) (term_at _ _ _ _)).eqTrans ((chart_term e i v hie).eqTrans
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
  have multiplied : Γ ⊢[PRAAx] qmul R (diagonal u w e) ≐ sum (multiplyBody termBody) (succ e) (chartData e v) :=
    (sum_multiply termBody R (succ e) (GaussianScalarExponentialDiagonal.data u w e)).eqSymm
  exact (factorial_power (chartPoint v) e).eqSymm.eqTrans ((qmul_congr (.eqRefl R) diag.eqSymm).eqTrans
    (multiplied.eqTrans (GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ entries)))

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
  have zeros : Γ ⊢[PRAAx] termsEqual (offB (rowBody chartMatrix)) (qzero : PTm 2) K (pairT (succ e) (pairT e v)) v := by
    unfold termsEqual
    ipra_enter [hl] using [subst_pairT,Syn.subst_shift,Syn.shift_subst]
    exact chart_zero_entry _ _ (var 0)
  have tail : Γ ⊢[PRAAx] sum (offB (rowBody chartMatrix)) K (pairT (succ e) (pairT e v)) ≐ qzero :=
    (GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ zeros).eqTrans (zero_body_sum K v)
  have split := GaussianRationalMatrixFiniteSums.sum_split (Γ := Γ) (rowBody chartMatrix) (succ e) K (pairT e v)
  have long : Γ ⊢[PRAAx] row chartMatrix e L v ≐ row chartMatrix e (succ e) v :=
    (GaussianRationalFiniteSum.sum_index_congr _ (eq_add_of_le hL) (.eqRefl _)).eqTrans (split.eqTrans
      ((qadd_congr (.eqRefl _) tail).eqTrans (qadd_zero_right _ (sum_canonical _ _ _))))
  exact (chart_power_exact e v).eqTrans long.eqSymm

#print axioms chart_power_exact
#print axioms chart_power

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.ChartRecentringBinomial
