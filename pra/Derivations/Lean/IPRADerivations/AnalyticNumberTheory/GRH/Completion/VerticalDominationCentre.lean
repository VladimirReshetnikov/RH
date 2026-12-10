import IPRADerivations.AnalyticNumberTheory.GRH.Completion.VerticalDominationRows
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.AgreementEndpointValue
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderPositiveLaplaceTail
import IPRADerivations.Analysis.FiniteOperations.FiniteSums.GaussianPositiveRadiusFiniteSum

/-!
# Domination at the centre: the window off the real axis is bounded by the real window

This is the finite form of `|F(σ+iτ)| ≤ F(σ)` for the Laplace transform `F` of a positive measure
(Landau's lemma). Notation of `VerticalWindowFamily`: the chart of the stage `t` of the window
along a path is `buffer (verticalWeight W a Kp) (lift a) d N (t, x)`, its value at the centre
(`AgreementEndpointValue.window_centre_value`) is

  `V_t = Σ_{i<N} w_i(t,x)`,   `w_i(t,x) = W_i(x)·λ_i(x)^t`,   `λ_i(x) = E_{K+1}(a_i(x)/2)`,

and `V_0 = Σ_{i<N} W_i(x)` (`stage_zero_sum`, `stage_zero_centre`): the value of the window at
the first centre. If the weights `W_i(x)` are nonnegative reals and the arguments `a_i(x)` are
purely imaginary (`VerticalDominationRows.imaginaryTerms`), then `|λ_i| ≤ (2^p+1)/2^p` and

  `|V_t| ≤ Σ_i W_i·|λ_i|^t ≤ ((2^p+1)/2^p)^t · Σ_i W_i = ((2^p+1)/2^p)^t · V_0`.

`boundBy z r` (`GaussianPositiveRadiusFiniteSum`) says: `r` is a nonnegative real and `|z| ≤ r`.

## Results

* `dominated_radius`: `boundBy z v`, `v` canonical and `|v| ≤ A/B` give `|z| ≤ A/B` (the modulus of
  a nonnegative real is the real itself);
* `weighted_node`: `boundBy (w·μ) (radiusPoint C D·w)` for a nonnegative real `w` (canonical or
  not) and `|μ| ≤ C/D`;
* `centre_node_dominated`, `centre_rows_dominated`: `boundBy (w_i(t,x)) (c·W_i(x))`,
  `c = radiusPoint ((2^p+1)^t) ((2^p)^t)`;
* `centre_sum_dominated`: **`boundBy (Σ_{i<N} w_i(t,x)) (c·Σ_{i<N} W_i(x))`**: the domination with
  the exact real comparator;
* `centre_sum_bound`: `|Σ_{i<N} W_i(x)| ≤ Bn/Bd` gives
  `|Σ_{i<N} w_i(t,x)| ≤ Bn·(2^p+1)^t/(Bd·(2^p)^t)`;
* `stage_zero_sum`, `stage_zero_centre`: `Σ_{i<N} w_i(0,x) ≐ Σ_{i<N} W_i(x)`, and the value of the
  chart of the stage `0` at the centre is `Σ_{i<N} W_i(x)` (no hypothesis);
* `centre_domination`: **the value of the chart of the stage `t` at the centre is at most
  `Bn·(2^p+1)^t/(Bd·(2^p)^t)`** if the value of the chart of the stage `0` at the centre is at most
  `Bn/Bd` (the degrees of the two charts are arbitrary);
* `centre_domination_three`: the same with the bound `3·Bn/Bd` at every stage `t ≤ 2^p`;
* `vert_window_domination`, `vert_window_domination_three`: the two statements for
  `VerticalWindowFamily.vertWindow W a Nw Kp` at `(t, q, x)` against `(0, q₀, x)`.

Not proved here (named hypotheses): the weights are nonnegative reals
(`positiveTerms W N x`), the arguments are purely imaginary (`imaginaryTerms a N x`) and bounded
(`|a_i(x)| ≤ R`), `1 ≤ R`, `1 ≤ Bd`, the degree equation `Kp(x) ≐ anchorDegree R p`, the bound
`Bn/Bd` of the value at the first centre, and `t ≤ 2^p` in the `_three` statements. Only the value
at the centre is bounded; nothing is proved about the other coefficients of the chart or about its
values away from the centre.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.VerticalDominationCentre

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (bounded_radius_mono)
open GaussianDominantPairAlgebra (radiusPoint radiusNumerator radius_numerator_norm radius_bounded
  subst_radiusPoint)
open GaussianExponentialImaginaryAxis (imaginary absorb_one)
open GaussianPositiveExponentialOrder (radius_real_representation)
open GaussianPositiveExponentialTermBound (actual_positive_fraction)
open GaussianPositiveRadiusFiniteSum (boundBy rowBounds subst_rowBounds sum_bound multiply_bound
  from_representation)
open GaussianPositiveRealArithmetic (positive positiveTerms subst_positiveTerms positive_term
  positive_multiply positive_one natural_representation)
open GaussianRationalFiniteSum (sum multiplyBody multiply_body_at sum_multiply sum_canonical termsEqual)
open GaussianRationalHorner (evaluate qmul canonical represents represents_congr positive_product
  qmul_canonical)
open GaussianRationalMetric (bounded subst_bounded bounded_to_cleared)
open GaussianRationalPolynomialExponential (scalarSum)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalReciprocal (power bound_congr bounded_product)
open GaussianRationalSyntheticDivision (qone qmul_congr)
open GaussianReciprocalHorner (qmul_one_right)
open GaussianUniformFiniteSumBound (summandsBounded subst_summandsBounded summand_bound_at)
open RationalGaussianEmbedding (axis_roundtrip embed_from_representation)
open RationalSupMetric (denominatorOf)
open PrimeRemainderLaplaceCoefficientBuffer (buffer)
open PrimeRemainderPositiveLaplaceTail (positive_self_radius)
open AnchorGermOverlap (anchorDegree subst_anchorDegree)
open WideTransformCharts (lift)
open AgreementEndpointCentre (centrePoint)
open AgreementEndpointValue (window_centre_value)
open VerticalWindowFamily (verticalWeight vertical_weight_at vertWindow vert_window_at)
open VerticalDominationPower (step_power_sharp ratio_three)
open VerticalDominationRows (imaginaryTerms subst_imaginaryTerms imaginary_term_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### A general fact -/

/-- A norm dominated by a nonnegative real `v` with `|v| ≤ A/B` is at most `A/B`. -/
theorem dominated_radius (z v A B : PTm n) (h : Γ ⊢[PRAAx] boundBy z v)
    (hc : Γ ⊢[PRAAx] canonical v) (hB : Γ ⊢[PRAAx] le one B)
    (hv : Γ ⊢[PRAAx] bounded v A B) : Γ ⊢[PRAAx] bounded z A B := by
  let E := denominatorOf (fstT v)
  let M := GaussianPositiveRealArithmetic.numerator (fstT v)
  have hE : Γ ⊢[PRAAx] le one E := RationalArgmin.denominator_positive _
  have real := natural_representation (fstT v) h.andE₁.andE₂
  have read := (GaussianTranslatedNonconstant.recode_eq v hc).eqSymm.eqTrans
    (axis_roundtrip v h.andE₁.andE₁)
  have rep : Γ ⊢[PRAAx] represents v (radiusNumerator M) E :=
    represents_congr read.eqSymm (GaussianRootAlgebra.equal_refl _) (.eqRefl _)
      (embed_from_representation _ _ _ real)
  have cleared := bounded_to_cleared v (radiusNumerator M) E A B hE hB rep hv
  have order : Γ ⊢[PRAAx] le (M*B) (A*E) :=
    Common.le_of_sq_le (le_congr
      ((congrMul (.eqRefl _) (radius_numerator_norm M)).eqTrans (by ipra_ring)) (by ipra_ring) cleared)
  exact bounded_radius_mono z M E A B hE hB order h.andE₂

/-! ### The rows against the real comparator -/

/-- One node: `boundBy (W·μ) (c·W)` for a nonnegative real `W` and `|μ| ≤ C/D`,
`c = radiusPoint C D`. -/
theorem weighted_node (w μ C D : PTm n) (hD : Γ ⊢[PRAAx] le one D)
    (hw : Γ ⊢[PRAAx] positive w) (hμ : Γ ⊢[PRAAx] bounded μ C D) :
    Γ ⊢[PRAAx] boundBy (qmul w μ) (qmul (radiusPoint C D) w) := by
  have self := positive_self_radius (qmul qone w) (positive_multiply _ _ positive_one hw)
    (qmul_canonical qone w)
  have factor := from_representation μ (radiusPoint C D) C D hD (actual_positive_fraction C D hD)
    (radius_real_representation C D hD) hμ
  exact GaussianPositiveRadiusFiniteSum.bound_congr
    ((absorb_one μ w).eqTrans (qmul_commutative μ w)) (absorb_one (radiusPoint C D) w)
    (multiply_bound _ _ _ _ factor self)

theorem centre_node_dominated (W a : PTm 2) (Kp : PTm 1) (i t x R p : PTm n)
    (hR : Γ ⊢[PRAAx] le one R) (hK : Γ ⊢[PRAAx] inst1 Kp x ≐ anchorDegree R p)
    (hw : Γ ⊢[PRAAx] positive (inst2 W i x))
    (ha : Γ ⊢[PRAAx] bounded (inst2 a i x) R one) (himag : Γ ⊢[PRAAx] imaginary (inst2 a i x)) :
    Γ ⊢[PRAAx] boundBy (inst2 (verticalWeight W a Kp) i (pairT t x))
      (inst2 (multiplyBody W) i (pairT (radiusPoint (pw (pw two p+one) t) (pw (pw two p) t)) x)) :=
  GaussianPositiveRadiusFiniteSum.bound_congr (vertical_weight_at W a Kp i t x).eqSymm
    (multiply_body_at W _ i x).eqSymm
    (weighted_node _ _ _ _ (pw_one_le (pw_one_le Common.one_le_two p) t) hw
      (step_power_sharp (inst2 a i x) R p (inst1 Kp x) t hR hK ha himag))

/-- The rows `boundBy (w_i(t,x)) (c·W_i(x))`, `i < N`. -/
theorem centre_rows_dominated (W a : PTm 2) (Kp : PTm 1) (N t x R p : PTm n)
    (hR : Γ ⊢[PRAAx] le one R) (hK : Γ ⊢[PRAAx] inst1 Kp x ≐ anchorDegree R p)
    (posW : Γ ⊢[PRAAx] positiveTerms W N x)
    (rowsA : Γ ⊢[PRAAx] summandsBounded a N x R one)
    (imagA : Γ ⊢[PRAAx] imaginaryTerms a N x) :
    Γ ⊢[PRAAx] rowBounds (verticalWeight W a Kp) (multiplyBody W) N (pairT t x)
      (pairT (radiusPoint (pw (pw two p+one) t) (pw (pw two p) t)) x) := by
  unfold rowBounds
  ipra_enter [hi] with [hR, hK, posW, rowsA, imagA] using [subst_summandsBounded, subst_pairT,
    subst_imaginaryTerms, subst_anchorDegree, subst_positiveTerms, subst_radiusPoint]
  exact centre_node_dominated W a Kp (var 0) _ _ _ _ hR hK (positive_term W _ _ (var 0) posW hi)
    (summand_bound_at a _ _ _ _ (var 0) rowsA hi) (imaginary_term_at a _ _ (var 0) imagA hi)

/-- **Domination with the exact real comparator**:
`boundBy (Σ_{i<N} w_i(t,x)) (c·Σ_{i<N} W_i(x))`, `c = radiusPoint ((2^p+1)^t) ((2^p)^t)`. -/
theorem centre_sum_dominated (W a : PTm 2) (Kp : PTm 1) (N t x R p : PTm n)
    (hR : Γ ⊢[PRAAx] le one R) (hK : Γ ⊢[PRAAx] inst1 Kp x ≐ anchorDegree R p)
    (posW : Γ ⊢[PRAAx] positiveTerms W N x)
    (rowsA : Γ ⊢[PRAAx] summandsBounded a N x R one)
    (imagA : Γ ⊢[PRAAx] imaginaryTerms a N x) :
    Γ ⊢[PRAAx] boundBy (sum (verticalWeight W a Kp) N (pairT t x))
      (qmul (radiusPoint (pw (pw two p+one) t) (pw (pw two p) t)) (sum W N x)) :=
  GaussianPositiveRadiusFiniteSum.bound_congr (.eqRefl _) (sum_multiply W _ N x)
    (sum_bound _ _ N _ _ (centre_rows_dominated W a Kp N t x R p hR hK posW rowsA imagA))

/-- `|Σ_{i<N} W_i(x)| ≤ Bn/Bd` gives `|Σ_{i<N} w_i(t,x)| ≤ Bn·(2^p+1)^t/(Bd·(2^p)^t)`. -/
theorem centre_sum_bound (W a : PTm 2) (Kp : PTm 1) (N t x R p Bn Bd : PTm n)
    (hR : Γ ⊢[PRAAx] le one R) (hBd : Γ ⊢[PRAAx] le one Bd)
    (hK : Γ ⊢[PRAAx] inst1 Kp x ≐ anchorDegree R p)
    (posW : Γ ⊢[PRAAx] positiveTerms W N x)
    (rowsA : Γ ⊢[PRAAx] summandsBounded a N x R one)
    (imagA : Γ ⊢[PRAAx] imaginaryTerms a N x)
    (h0 : Γ ⊢[PRAAx] bounded (sum W N x) Bn Bd) :
    Γ ⊢[PRAAx] bounded (sum (verticalWeight W a Kp) N (pairT t x))
      (Bn*pw (pw two p+one) t) (Bd*pw (pw two p) t) :=
  let hD : Γ ⊢[PRAAx] le one (pw (pw two p) t) := pw_one_le (pw_one_le Common.one_le_two p) t
  bound_congr (.eqRefl _) (mul_comm _ _) (mul_comm _ _)
    (dominated_radius _ _ _ _ (centre_sum_dominated W a Kp N t x R p hR hK posW rowsA imagA)
      (qmul_canonical _ _) (positive_product _ _ hD hBd)
      (bounded_product _ _ _ _ Bn Bd hD hBd (radius_bounded _ _ hD) h0))

/-! ### The first centre -/

/-- `Σ_{i<N} w_i(0,x) ≐ Σ_{i<N} W_i(x)`. -/
theorem stage_zero_sum (W a : PTm 2) (Kp : PTm 1) (N x : PTm n) :
    Γ ⊢[PRAAx] sum (verticalWeight W a Kp) N (pairT zero x) ≐ sum W N x := by
  have node : ∀ {m : ℕ} {Δ : List (Fm PTm m)} (i y : PTm m),
      Δ ⊢[PRAAx] inst2 (verticalWeight W a Kp) i (pairT zero y) ≐
        inst2 (multiplyBody W) i (pairT qone y) := fun i y =>
    (vertical_weight_at W a Kp i zero y).eqTrans
      ((qmul_congr (.eqRefl _) (GaussianRationalReciprocal.power_zero _)).eqTrans
        ((qmul_commutative _ _).eqTrans (multiply_body_at W qone i y).eqSymm))
  have terms : Γ ⊢[PRAAx] termsEqual (verticalWeight W a Kp) (multiplyBody W) N
      (pairT zero x) (pairT qone x) := by
    unfold termsEqual; ipra_enter [] using [subst_pairT, GaussianRationalSyntheticDivision.subst_qone]
    exact .impI (node (var 0) _)
  exact (GaussianRationalFiniteSum.sum_congr_bounded _ _ N _ _ terms).eqTrans ((sum_multiply W qone N x).eqTrans
    ((qmul_commutative _ _).eqTrans (qmul_one_right _ (sum_canonical _ _ _))))

/-- The value of the chart of the stage `0` at the centre is `Σ_{i<N} W_i(x)`. -/
theorem stage_zero_centre (W a : PTm 2) (Kp : PTm 1) (d N x : PTm n) :
    Γ ⊢[PRAAx] evaluate (buffer (verticalWeight W a Kp) (lift a) d N (pairT zero x)) centrePoint ≐
      sum W N x :=
  (window_centre_value _ _ d N _).eqTrans (stage_zero_sum W a Kp N x)

/-! ### Domination at the centre -/

/-- **Domination at the centre.** If the value of the chart of the stage `0` at the centre is at
most `Bn/Bd`, the value of the chart of the stage `t` at the centre is at most
`Bn·(2^p+1)^t/(Bd·(2^p)^t)`. -/
theorem centre_domination (W a : PTm 2) (Kp : PTm 1) (d d0 N t x R p Bn Bd : PTm n)
    (hR : Γ ⊢[PRAAx] le one R) (hBd : Γ ⊢[PRAAx] le one Bd)
    (hK : Γ ⊢[PRAAx] inst1 Kp x ≐ anchorDegree R p)
    (posW : Γ ⊢[PRAAx] positiveTerms W N x)
    (rowsA : Γ ⊢[PRAAx] summandsBounded a N x R one)
    (imagA : Γ ⊢[PRAAx] imaginaryTerms a N x)
    (h0 : Γ ⊢[PRAAx] bounded
      (evaluate (buffer (verticalWeight W a Kp) (lift a) d0 N (pairT zero x)) centrePoint) Bn Bd) :
    Γ ⊢[PRAAx] bounded
      (evaluate (buffer (verticalWeight W a Kp) (lift a) d N (pairT t x)) centrePoint)
      (Bn*pw (pw two p+one) t) (Bd*pw (pw two p) t) :=
  bound_congr (window_centre_value _ _ d N _).eqSymm (.eqRefl _) (.eqRefl _)
    (centre_sum_bound W a Kp N t x R p Bn Bd hR hBd hK posW rowsA imagA
      (bound_congr (stage_zero_centre W a Kp d0 N x) (.eqRefl _) (.eqRefl _) h0))

/-- **Domination at the centre on a path of at most `2^p` steps**: the value at the centre of the
stage `t ≤ 2^p` is at most `3·Bn/Bd`. -/
theorem centre_domination_three (W a : PTm 2) (Kp : PTm 1) (d d0 N t x R p Bn Bd : PTm n)
    (hR : Γ ⊢[PRAAx] le one R) (hBd : Γ ⊢[PRAAx] le one Bd)
    (hK : Γ ⊢[PRAAx] inst1 Kp x ≐ anchorDegree R p) (ht : Γ ⊢[PRAAx] le t (pw two p))
    (posW : Γ ⊢[PRAAx] positiveTerms W N x)
    (rowsA : Γ ⊢[PRAAx] summandsBounded a N x R one)
    (imagA : Γ ⊢[PRAAx] imaginaryTerms a N x)
    (h0 : Γ ⊢[PRAAx] bounded
      (evaluate (buffer (verticalWeight W a Kp) (lift a) d0 N (pairT zero x)) centrePoint) Bn Bd) :
    Γ ⊢[PRAAx] bounded
      (evaluate (buffer (verticalWeight W a Kp) (lift a) d N (pairT t x)) centrePoint)
      (Bn*num 3) Bd :=
  let hP : Γ ⊢[PRAAx] le one (pw two p) := pw_one_le Common.one_le_two p
  bounded_radius_mono _ _ _ _ _ (positive_product _ _ hBd (pw_one_le hP t)) hBd
    (le_congr (by ipra_ring) (by ipra_ring)
      (mul_le_mul_left (Bn*Bd) (ratio_three (pw two p) t hP ht)))
    (centre_domination W a Kp d d0 N t x R p Bn Bd hR hBd hK posW rowsA imagA h0)

/-! ### The window family -/

/-- **Domination at the centre for the window along the path**, the stage `t` against the stage
`0` (the demands `q`, `q₀` are arbitrary: the charts do not depend on them). -/
theorem vert_window_domination (W a : PTm 2) (Nw Kp : PTm 1) (t q q0 x R p Bn Bd : PTm n)
    (hR : Γ ⊢[PRAAx] le one R) (hBd : Γ ⊢[PRAAx] le one Bd)
    (hK : Γ ⊢[PRAAx] inst1 Kp x ≐ anchorDegree R p)
    (posW : Γ ⊢[PRAAx] positiveTerms W (inst1 Nw x) x)
    (rowsA : Γ ⊢[PRAAx] summandsBounded a (inst1 Nw x) x R one)
    (imagA : Γ ⊢[PRAAx] imaginaryTerms a (inst1 Nw x) x)
    (h0 : Γ ⊢[PRAAx] bounded (evaluate (inst3 (vertWindow W a Nw Kp) zero q0 x) centrePoint) Bn Bd) :
    Γ ⊢[PRAAx] bounded (evaluate (inst3 (vertWindow W a Nw Kp) t q x) centrePoint)
      (Bn*pw (pw two p+one) t) (Bd*pw (pw two p) t) := by
  rw [vert_window_at] at h0 ⊢
  exact centre_domination W a Kp _ _ _ t x R p Bn Bd hR hBd hK posW rowsA imagA h0

/-- The same on a path of at most `2^p` steps: the value at the centre is at most `3·Bn/Bd`. -/
theorem vert_window_domination_three (W a : PTm 2) (Nw Kp : PTm 1) (t q q0 x R p Bn Bd : PTm n)
    (hR : Γ ⊢[PRAAx] le one R) (hBd : Γ ⊢[PRAAx] le one Bd)
    (hK : Γ ⊢[PRAAx] inst1 Kp x ≐ anchorDegree R p) (ht : Γ ⊢[PRAAx] le t (pw two p))
    (posW : Γ ⊢[PRAAx] positiveTerms W (inst1 Nw x) x)
    (rowsA : Γ ⊢[PRAAx] summandsBounded a (inst1 Nw x) x R one)
    (imagA : Γ ⊢[PRAAx] imaginaryTerms a (inst1 Nw x) x)
    (h0 : Γ ⊢[PRAAx] bounded (evaluate (inst3 (vertWindow W a Nw Kp) zero q0 x) centrePoint) Bn Bd) :
    Γ ⊢[PRAAx] bounded (evaluate (inst3 (vertWindow W a Nw Kp) t q x) centrePoint) (Bn*num 3) Bd := by
  rw [vert_window_at] at h0 ⊢
  exact centre_domination_three W a Kp _ _ _ t x R p Bn Bd hR hBd hK ht posW rowsA imagA h0

#print axioms dominated_radius
#print axioms centre_sum_dominated
#print axioms centre_sum_bound
#print axioms stage_zero_centre
#print axioms centre_domination
#print axioms centre_domination_three
#print axioms vert_window_domination
#print axioms vert_window_domination_three

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.VerticalDominationCentre
