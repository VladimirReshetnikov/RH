import IPRADerivations.AnalyticNumberTheory.GRH.Completion.VerticalMassFormat
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.VerticalTurnArguments
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.VerticalWindowFamily
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.WideCapCoefficients
import IPRADerivations.Analysis.Exponential.FiniteSeries.Products.GaussianScalarExponentialScaling

/-!
# The coefficients of the vertical chart are dominated by the moments of the real window

Notation of `VerticalWindowFamily`, `VerticalTurnArguments` and `WideTransformCap`. The chart of the
stage `t` of the window along a path is `buffer (verticalWeight W a Kp) (lift a) d N (t, x)`,

  `ζ ↦ Σ_{i<N} w_i(t,x)·E_{d+1}(ζ·a_i(x))`,   `w_i(t,x) = W_i(x)·λ_i(x)^t`,
  `λ_i(x) = E_{K+1}(a_i(x)/2)`,   `K = Kp(x)`.

Its coefficient of degree `j` is the column `Σ_{i<N} w_i(t,x)·a_i(x)^j/j!` of the matrix
`matrix (verticalWeight W a Kp) (lift a)` (`PrimeRemainderLaplaceCoefficientBuffer.coefficient_at`).
The real window with the same starting weights and the real arguments `b_i` has the moments
`m_j = Σ_{i<N} W_i(x)·b_i(x)^j/j! = column (matrix W b) j N x`. If `a_i = v·b_i`
(`turnedTerms a b N x v`), the entry of the vertical matrix is

  `W_i·λ_i^t·(v·b_i)^j/j! = (W_i·b_i^j/j!)·(λ_i^t·v^j)`,

the entry of the real matrix times one scalar. For nonnegative real `W_i`, `b_i`, a purely
imaginary `v` with `|v| ≤ 1/2`, `|a_i| ≤ R`, `Kp(x) ≐ anchorDegree R q` and `t ≤ 2^q` the scalar
has modulus at most `3/2^j` (`VerticalDominationPower.step_power_three`).

## Results

* `turn_factor_bound`: `|λ^t·v^j| ≤ 3/2^j`;
* `dominated_entry`, `dominated_rows`: `boundBy (entry of the vertical matrix) ((3/2^j)·(entry of
  the real matrix))` on the node range;
* `vertical_column_dominated`: **`boundBy (column (matrix (verticalWeight W a Kp) (lift a)) j N (t,x))
  ((3/2^j)·column (matrix W b) j N x)`**: the `j`-th coefficient of the vertical chart of the stage
  `t` is dominated by `3/2^j` times the `j`-th moment of the real window, with the exact real
  comparator. No bound of `R`, of the node count or of the mass occurs;
* `vertical_column_bound`: `m_j ≤ A/D` gives `|c_j| ≤ 3·A/(2^j·D)`;
* `vertical_coefficient_cap`: from the table `m_j ≤ A/2^j`, `j ≤ d`
  (`WideCapCoefficients.columnCaps W b N (d+1) x A 1`): the coefficients of the vertical chart of
  degree `d` satisfy `|c_j| ≤ 3·A/4^j`, `j ≤ d`;
* `zero_entry`, `zero_moment`: `column (matrix W b) 0 N x ≐ Σ_{i<N} W_i(x)` (the moment of degree
  zero is the sum of the weights), and `weights_sum_cap`: the table gives `|Σ_{i<N} W_i(x)| ≤ A`.

Not proved here (named hypotheses): `1 ≤ R`, the degree equation `Kp(x) ≐ anchorDegree R q`,
`t ≤ 2^q`, `positiveTerms W N x`, `positiveTerms b N x`, `turnedTerms a b N x v`, `imaginary v`,
`|v| ≤ 1/2`, `|a_i(x)| ≤ R` on the node range, and the table of the real moments. The table is a
hypothesis about the real window `(W, b)` at the datum `x`; nothing here relates `(W, b)` to a
stage of the real continuation.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.VerticalCapColumns

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianBalancedRadiusSyntax (coefficient)
open GaussianCoefficientNameBounds (unit subst_unit unit_positive)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded subst_radiusPoint)
open GaussianExponentialImaginaryAxis (imaginary subst_imaginary)
open GaussianPositiveExponentialProduct (positive_coefficient)
open GaussianPositiveRadiusFiniteSum (boundBy rowBounds sum_bound)
open GaussianPositiveRadiusSumDistance (scaled_bound)
open GaussianPositiveRealArithmetic (positive positive_multiply positiveTerms subst_positiveTerms
  positive_term)
open GaussianRationalFiniteSum (sum multiplyBody multiply_body_at sum_multiply sum_canonical
  termsEqual)
open GaussianRationalFubini (column columnBody column_entry)
open GaussianRationalHorner (qmul qmul_canonical)
open GaussianRationalMetric (bounded subst_bounded)
open GaussianRationalPolynomialExponential (scalarSum)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalReciprocal (power bound_congr bounded_product bounded_power)
open GaussianRationalSyntheticDivision (qone qmul_congr)
open GaussianReciprocalHorner (qmul_one_right)
open GaussianScalarExponentialDiagonal (coefficient_congr coefficient_zero)
open GaussianScalarExponentialScaling (scaled_term)
open GaussianUniformFiniteSumBound (summandsBounded subst_summandsBounded summand_bound_at)
open PrimeRemainderLaplaceCoefficientBuffer (buffer coefficient_at)
open PrimeRemainderPositiveLaplaceMoments (matrix entry subst_entry)
open PrimeRemainderPositiveLaplaceTail (positive_self_radius)
open AnchorGermOverlap (anchorDegree subst_anchorDegree)
open WideTransformCharts (lift lift_eq)
open WideCapCoefficients (columnCaps subst_columnCaps caps_at)
open VerticalWindowFamily (verticalWeight vertical_weight_at)
open VerticalDominationPower (step_power_three)
open VerticalDominationRows (imaginaryTerms subst_imaginaryTerms imaginary_term_at)
open VerticalDominationCentre (dominated_radius)
open VerticalTurnArguments (turnedTerms subst_turnedTerms turned_term_at turned_imaginary_positive)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem matrix_entry (weight argument : PTm 2) (i j x : PTm n) :
    inst3 (matrix weight argument) i j x = entry weight argument i j x := by
  simp only [matrix,inst3,subst_entry,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
    Matrix.head_cons,Matrix.tail_cons]

/-- The entry of a column body, as an entry of the matrix. -/
private theorem column_body_entry (weight argument : PTm 2) (i j x : PTm n) :
    Γ ⊢[PRAAx] inst2 (columnBody (matrix weight argument)) i (pairT j x) ≐
      entry weight argument i j x := by
  have h := column_entry (Γ := Γ) (matrix weight argument) i j x
  rw [matrix_entry] at h
  exact h

/-! ### The scalar factor -/

/-- `|λ^t·v^j| ≤ 3/2^j` for `λ = E_{K+1}(a/2)`, `a` purely imaginary, `|a| ≤ R`,
`K ≐ anchorDegree R q`, `t ≤ 2^q` and `|v| ≤ 1/2`. -/
theorem turn_factor_bound (a v R q K t j : PTm n) (hR : Γ ⊢[PRAAx] le one R)
    (hK : Γ ⊢[PRAAx] K ≐ anchorDegree R q) (ha : Γ ⊢[PRAAx] bounded a R one)
    (himag : Γ ⊢[PRAAx] imaginary a) (ht : Γ ⊢[PRAAx] le t (pw two q))
    (hv : Γ ⊢[PRAAx] bounded v one two) :
    Γ ⊢[PRAAx] bounded
      (qmul (power (scalarSum (qmul a LogDerivGermOverlap.half) K) t) (power v j))
      (num 3) (unit j) :=
  bound_congr (.eqRefl _)
    ((congrMul (.eqRefl _) (Order.pw_one_base j)).eqTrans (Common.mul_one_right (num 3)))
    (one_mul (unit j))
    (bounded_product _ _ (num 3) one (pw one j) (pw two j) (le_refl one) (unit_positive j)
      (step_power_three a R q K t hR hK ha himag ht)
      (bounded_power v one two j Common.one_le_two hv))

/-! ### One entry -/

/-- The entry of the vertical matrix is the entry of the real matrix times `λ_i^t·v^j`. -/
theorem turned_entry (W a b : PTm 2) (Kp : PTm 1) (i j t x v : PTm n)
    (hab : Γ ⊢[PRAAx] inst2 a i x ≐ qmul v (inst2 b i x)) :
    Γ ⊢[PRAAx] entry (verticalWeight W a Kp) (lift a) i j (pairT t x) ≐
      qmul (entry W b i j x)
        (qmul (power (scalarSum (qmul (inst2 a i x) LogDerivGermOverlap.half) (inst1 Kp x)) t)
          (power v j)) := by
  unfold entry
  exact (qmul_congr (vertical_weight_at W a Kp i t x)
    (coefficient_congr ((lift_eq a i t x).eqTrans hab) (.eqRefl j))).eqTrans
      (scaled_term _ _ v _ j)

/-- **One entry**: `boundBy (W_i·λ_i^t·(v·b_i)^j/j!) ((3/2^j)·W_i·b_i^j/j!)`. -/
theorem dominated_entry (W a b : PTm 2) (Kp : PTm 1) (i j t x v R q : PTm n)
    (hR : Γ ⊢[PRAAx] le one R) (hK : Γ ⊢[PRAAx] inst1 Kp x ≐ anchorDegree R q)
    (ht : Γ ⊢[PRAAx] le t (pw two q))
    (hw : Γ ⊢[PRAAx] positive (inst2 W i x)) (hb : Γ ⊢[PRAAx] positive (inst2 b i x))
    (hab : Γ ⊢[PRAAx] inst2 a i x ≐ qmul v (inst2 b i x))
    (ha : Γ ⊢[PRAAx] bounded (inst2 a i x) R one) (himag : Γ ⊢[PRAAx] imaginary (inst2 a i x))
    (hv : Γ ⊢[PRAAx] bounded v one two) :
    Γ ⊢[PRAAx] boundBy
      (inst2 (columnBody (matrix (verticalWeight W a Kp) (lift a))) i (pairT j (pairT t x)))
      (inst2 (multiplyBody (columnBody (matrix W b))) i
        (pairT (radiusPoint (num 3) (unit j)) (pairT j x))) := by
  have left := column_body_entry (Γ := Γ) (verticalWeight W a Kp) (lift a) i j (pairT t x)
  have right := column_body_entry (Γ := Γ) W b i j x
  have pos : Γ ⊢[PRAAx] positive (entry W b i j x) := by
    unfold entry; exact positive_multiply _ _ hw (positive_coefficient _ _ hb)
  have can : Γ ⊢[PRAAx] GaussianRationalHorner.canonical (entry W b i j x) := by
    unfold entry; exact qmul_canonical _ _
  exact GaussianPositiveRadiusFiniteSum.bound_congr
    (left.eqTrans (turned_entry W a b Kp i j t x v hab)).eqSymm
    ((multiply_body_at _ _ i (pairT j x)).eqTrans (qmul_congr (.eqRefl _) right)).eqSymm
    (scaled_bound _ _ _ (num 3) (unit j) (unit_positive j) (positive_self_radius _ pos can)
      (turn_factor_bound (inst2 a i x) v R q (inst1 Kp x) t j hR hK ha himag ht hv))

/-- The rows of the domination on the node range. -/
theorem dominated_rows (W a b : PTm 2) (Kp : PTm 1) (N j t x v R q : PTm n)
    (hR : Γ ⊢[PRAAx] le one R) (hK : Γ ⊢[PRAAx] inst1 Kp x ≐ anchorDegree R q)
    (ht : Γ ⊢[PRAAx] le t (pw two q))
    (posW : Γ ⊢[PRAAx] positiveTerms W N x) (posB : Γ ⊢[PRAAx] positiveTerms b N x)
    (turned : Γ ⊢[PRAAx] turnedTerms a b N x v)
    (hv : Γ ⊢[PRAAx] imaginary v) (hU : Γ ⊢[PRAAx] bounded v one two)
    (rowsA : Γ ⊢[PRAAx] summandsBounded a N x R one) :
    Γ ⊢[PRAAx] rowBounds (columnBody (matrix (verticalWeight W a Kp) (lift a)))
      (multiplyBody (columnBody (matrix W b))) N (pairT j (pairT t x))
      (pairT (radiusPoint (num 3) (unit j)) (pairT j x)) := by
  have imagA := turned_imaginary_positive a b N x v turned hv posB
  unfold rowBounds
  ipra_enter [hi] with [hR, hK, ht, posW, posB, turned, hU, rowsA, imagA] using
    [subst_summandsBounded, subst_pairT, subst_imaginaryTerms, subst_anchorDegree,
      subst_positiveTerms, subst_turnedTerms, subst_bounded, subst_radiusPoint, subst_unit,
      LeanProofs.IPRA.PTm.subst_num]
  rw [← GaussianRationalFubini.column_body_at]
  exact dominated_entry W a b Kp (var 0) (Syn.shift j) (Syn.shift t) (Syn.shift x) (Syn.shift v)
    (Syn.shift R) (Syn.shift q) hR hK ht
    (positive_term W _ _ (var 0) posW hi) (positive_term b _ _ (var 0) posB hi)
    (turned_term_at a b _ _ _ (var 0) turned hi)
    (summand_bound_at a _ _ _ _ (var 0) rowsA hi) (imaginary_term_at a _ _ (var 0) imagA hi) hU

/-! ### The columns -/

/-- **The `j`-th coefficient of the vertical chart of the stage `t` is dominated by `3/2^j` times
the `j`-th moment of the real window.** -/
theorem vertical_column_dominated (W a b : PTm 2) (Kp : PTm 1) (N j t x v R q : PTm n)
    (hR : Γ ⊢[PRAAx] le one R) (hK : Γ ⊢[PRAAx] inst1 Kp x ≐ anchorDegree R q)
    (ht : Γ ⊢[PRAAx] le t (pw two q))
    (posW : Γ ⊢[PRAAx] positiveTerms W N x) (posB : Γ ⊢[PRAAx] positiveTerms b N x)
    (turned : Γ ⊢[PRAAx] turnedTerms a b N x v)
    (hv : Γ ⊢[PRAAx] imaginary v) (hU : Γ ⊢[PRAAx] bounded v one two)
    (rowsA : Γ ⊢[PRAAx] summandsBounded a N x R one) :
    Γ ⊢[PRAAx] boundBy (column (matrix (verticalWeight W a Kp) (lift a)) j N (pairT t x))
      (qmul (radiusPoint (num 3) (unit j)) (column (matrix W b) j N x)) := by
  unfold column
  exact GaussianPositiveRadiusFiniteSum.bound_congr (.eqRefl _) (sum_multiply _ _ N (pairT j x))
    (sum_bound _ _ N _ _
      (dominated_rows W a b Kp N j t x v R q hR hK ht posW posB turned hv hU rowsA))

/-- A bound `A/D` of the real moment gives the bound `3·A/(2^j·D)` of the vertical coefficient. -/
theorem vertical_column_bound (W a b : PTm 2) (Kp : PTm 1) (N j t x v R q A D : PTm n)
    (hR : Γ ⊢[PRAAx] le one R) (hK : Γ ⊢[PRAAx] inst1 Kp x ≐ anchorDegree R q)
    (ht : Γ ⊢[PRAAx] le t (pw two q))
    (posW : Γ ⊢[PRAAx] positiveTerms W N x) (posB : Γ ⊢[PRAAx] positiveTerms b N x)
    (turned : Γ ⊢[PRAAx] turnedTerms a b N x v)
    (hv : Γ ⊢[PRAAx] imaginary v) (hU : Γ ⊢[PRAAx] bounded v one two)
    (rowsA : Γ ⊢[PRAAx] summandsBounded a N x R one)
    (hD : Γ ⊢[PRAAx] le one D)
    (cap : Γ ⊢[PRAAx] bounded (column (matrix W b) j N x) A D) :
    Γ ⊢[PRAAx] bounded (column (matrix (verticalWeight W a Kp) (lift a)) j N (pairT t x))
      (num 3*A) (unit j*D) :=
  have hj : Γ ⊢[PRAAx] le one (unit j) := unit_positive j
  dominated_radius _ _ _ _
    (vertical_column_dominated W a b Kp N j t x v R q hR hK ht posW posB turned hv hU rowsA)
    (qmul_canonical _ _) (by ipra_pos)
    (bounded_product _ _ (num 3) (unit j) A D hj hD (radius_bounded (num 3) (unit j) hj) cap)

/-- **The coefficients of the vertical chart of degree `d`**: from the table `m_j ≤ A/2^j`,
`j ≤ d`, of the real moments, `|c_j| ≤ 3·A/4^j` for `j ≤ d`. -/
theorem vertical_coefficient_cap (W a b : PTm 2) (Kp : PTm 1) (N d j t x v R q A : PTm n)
    (hR : Γ ⊢[PRAAx] le one R) (hK : Γ ⊢[PRAAx] inst1 Kp x ≐ anchorDegree R q)
    (ht : Γ ⊢[PRAAx] le t (pw two q))
    (posW : Γ ⊢[PRAAx] positiveTerms W N x) (posB : Γ ⊢[PRAAx] positiveTerms b N x)
    (turned : Γ ⊢[PRAAx] turnedTerms a b N x v)
    (hv : Γ ⊢[PRAAx] imaginary v) (hU : Γ ⊢[PRAAx] bounded v one two)
    (rowsA : Γ ⊢[PRAAx] summandsBounded a N x R one)
    (caps : Γ ⊢[PRAAx] columnCaps W b N (succ d) x A one)
    (hj : Γ ⊢[PRAAx] lt j (succ d)) :
    Γ ⊢[PRAAx] bounded
      (coefficient (buffer (verticalWeight W a Kp) (lift a) d N (pairT t x)) d j)
      (num 3*A) (unit (two*j)) := by
  have e : Γ ⊢[PRAAx] unit j*unit (one*j) ≐ unit (two*j) := by
    dsimp only [unit]
    exact (pw_add two j (one*j)).eqSymm.eqTrans (congrAp2 powF (by ipra_ring) (.eqRefl two))
  exact bound_congr (coefficient_at _ _ d N _ j hj).eqSymm (.eqRefl _) e
    (vertical_column_bound W a b Kp N j t x v R q A (unit (one*j)) hR hK ht posW posB turned hv hU
      rowsA (unit_positive _) (caps_at W b N (succ d) x A one j caps hj))

/-! ### The moment of degree zero -/

/-- The entry of degree zero is the weight: `W_i·(b_i^0/0!) ≐ 1·W_i`. -/
theorem zero_entry (W b : PTm 2) (i x : PTm n) :
    Γ ⊢[PRAAx] entry W b i zero x ≐ qmul qone (inst2 W i x) := by
  unfold entry
  exact (qmul_congr (.eqRefl _) (coefficient_zero _)).eqTrans (qmul_commutative _ _)

/-- **The moment of degree zero is the sum of the weights.** -/
theorem zero_moment (W b : PTm 2) (N x : PTm n) :
    Γ ⊢[PRAAx] column (matrix W b) zero N x ≐ sum W N x := by
  have terms : Γ ⊢[PRAAx] termsEqual (columnBody (matrix W b)) (multiplyBody W) N
      (pairT zero x) (pairT qone x) := by
    unfold termsEqual
    ipra_enter [] using [subst_pairT, GaussianRationalSyntheticDivision.subst_qone]
    refine .impI ?_
    rw [← GaussianRationalFubini.column_body_at]
    exact (column_body_entry W b (var 0) zero (Syn.shift x)).eqTrans
      ((zero_entry W b (var 0) (Syn.shift x)).eqTrans
        (multiply_body_at W qone (var 0) (Syn.shift x)).eqSymm)
  unfold column
  exact (GaussianRationalFiniteSum.sum_congr_bounded _ _ N _ _ terms).eqTrans
    ((sum_multiply W qone N x).eqTrans
      ((qmul_commutative _ _).eqTrans (qmul_one_right _ (sum_canonical _ _ _))))

/-- The table of the real moments bounds the sum of the weights: `|Σ_{i<N} W_i(x)| ≤ A`. -/
theorem weights_sum_cap (W b : PTm 2) (N d x A : PTm n)
    (caps : Γ ⊢[PRAAx] columnCaps W b N (succ d) x A one) :
    Γ ⊢[PRAAx] bounded (sum W N x) A one := by
  have e : Γ ⊢[PRAAx] unit (one*zero) ≐ one := by
    dsimp only [unit]
    exact (congrAp2 powF (by ipra_ring : Γ ⊢[PRAAx] one*zero ≐ zero) (.eqRefl two)).eqTrans
      (pw_zero two)
  exact bound_congr (zero_moment W b N x) (.eqRefl _) e
    (caps_at W b N (succ d) x A one zero caps (zero_lt_succ d))

#print axioms turn_factor_bound
#print axioms vertical_column_dominated
#print axioms vertical_column_bound
#print axioms vertical_coefficient_cap
#print axioms zero_moment
#print axioms weights_sum_cap

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.VerticalCapColumns
