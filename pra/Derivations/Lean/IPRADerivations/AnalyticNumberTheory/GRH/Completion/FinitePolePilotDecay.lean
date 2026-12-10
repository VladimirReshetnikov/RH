import IPRADerivations.AnalyticNumberTheory.GRH.Completion.FinitePolePilotPower
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderPositiveLaplaceFiniteStep

/-!
# Decay of a truncated exponential under contraction of its argument

Let `y = a/c` and `Y = r·a/c` be positive rationals with `r ≥ 2`, and let `E_K(q) = ∑_{j<K} q^j/j!`
be the truncated exponential of the library (`scalarPrefix`). If `y ≥ 2t` and `K ≥ 2t`, then

  `E_K(y) ≤ (2 / 2^t) · E_K(Y)`                                  (`contracted_prefix`).

The truncation order `K` is the same on both sides and is not related to the size of `y`: the
terms of index `j < t` of `E_K(y)` are compared with the terms of index `t + j` of `E_K(Y)`
(`low_term`, using `(t+j)!/j! ≤ (2t)^t ≤ y^t`), and the terms of index `m ≥ t` with the term of
the same index (`high_term`, using `r^m ≥ 2^t`).

This is the finite form of the factor `e^{-ρL'}` of the paper's tail estimate: a node `v` of a
Laplace quadrature beyond the shorter cutoff contributes to the transform on the inner disk at
most `2^{1-t}` times its contribution at the shifted real point.

`real_sum_monotone` is the general comparison of two finite sums of real parts term by term.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.FinitePolePilotDecay

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.Products (fact)
open GaussianCoefficientNameBounds (unit unit_positive subst_unit)
open GaussianDominantPairAlgebra (radiusPoint radius_multiply radius_congr subst_radiusPoint)
open GaussianEulerIncompleteFactorialDenominator (radius_add_same)
open GaussianPositiveExponentialOrder (radius_real_representation)
open GaussianPositiveExponentialProduct (scalar_le_add real_product)
open GaussianPositiveExponentialTermBound
  (term_fraction actual_positive_fraction positive_prefix positive_suffix prefix_real_mono)
open GaussianPositiveRealArithmetic (positive)
open GaussianRationalCoefficientScaling (qmul_add)
open GaussianRationalExponentialTail (scalarPrefix tail prefix_split body_at data subst_data shiftedBody tail_canonical)
open GaussianRationalFiniteSum (sum subst_sum multiplyBody multiply_body_at sum_multiply)
open GaussianRationalHorner (qadd qmul qzero positive_product)
open GaussianRationalMetric (comparison_of_cleared)
open GaussianRationalPolynomialExponential (scalarBody scalar_body_at factorial_positive)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalSyntheticBounds (add_monotone)
open GaussianRationalSyntheticDivision (qmul_congr qadd_congr)
open GaussianScalarExponentialDiagonal (coefficient)
open RationalArgmin (rationalLE rationalLE_congr transitive reflexive)
open RationalGaussianRealPart (real_add)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- `A/B ≤ C/D` for natural fractions with the cleared comparison `D·A ≤ C·B`. -/
theorem radius_order (A B C D : PTm n) (hB : Γ ⊢[PRAAx] le one B) (hD : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] le (D*A) (C*B)) :
    Γ ⊢[PRAAx] rationalLE (fstT (radiusPoint A B)) (fstT (radiusPoint C D)) :=
  comparison_of_cleared _ _ _ _ B D hB hD
    (radius_real_representation A B hB) (radius_real_representation C D hD) h

/-- Multiplication by a nonnegative real preserves the order of real parts. -/
theorem scale_monotone (d u v : PTm n) (hd : Γ ⊢[PRAAx] positive d) (hu : Γ ⊢[PRAAx] positive u)
    (hv : Γ ⊢[PRAAx] positive v) (h : Γ ⊢[PRAAx] rationalLE (fstT u) (fstT v)) :
    Γ ⊢[PRAAx] rationalLE (fstT (qmul d u)) (fstT (qmul d v)) :=
  rationalLE_congr (real_product d u hu.andE₁).eqSymm (real_product d v hv.andE₁).eqSymm
    (RationalArithmetic.multiply_monotone _ _ _ hd.andE₂ h)

/-! ### Termwise comparison of finite sums of real parts -/

def realRows (f g : PTm 2) (N x y : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift N) ⟶ rationalLE (fstT (inst2 f (var 0) (Syn.shift x))) (fstT (inst2 g (var 0) (Syn.shift y))))
ipra_subst realRows [Syn.subst_shift,Syn.shift_subst]

theorem real_row_at (f g : PTm 2) (N x y i : PTm n) (h : Γ ⊢[PRAAx] realRows f g N x y)
    (hi : Γ ⊢[PRAAx] lt i N) : Γ ⊢[PRAAx] rationalLE (fstT (inst2 f i x)) (fstT (inst2 g i y)) := by
  ipra_elim h at i with [hi] using [realRows]

/-- If every term of one finite sum has real part at most that of the corresponding term of
another, the same holds for the two sums. -/
theorem real_sum_monotone (f g : PTm 2) (N x y : PTm n) (h : Γ ⊢[PRAAx] realRows f g N x y) :
    Γ ⊢[PRAAx] rationalLE (fstT (sum f N x)) (fstT (sum g N y)) := by
  ipra_qfind_upto N with (rationalLE (fstT (sum f (var 0) (Syn.shift x))) (fstT (sum g (var 0) (Syn.shift y))))
    (le_QF _ _)
  · exact rationalLE_congr (congrFst (GaussianRationalFiniteSum.sum_zero f x)).eqSymm
      (congrFst (GaussianRationalFiniteSum.sum_zero g y)).eqSymm (reflexive (fstT qzero))
  · ipra_step [ih, hlt] with [h]
    exact rationalLE_congr
      ((congrFst (GaussianRationalFiniteSum.sum_succ f (var 0) (Syn.shift x))).eqTrans (real_add _ _)).eqSymm
      ((congrFst (GaussianRationalFiniteSum.sum_succ g (var 0) (Syn.shift y))).eqTrans (real_add _ _)).eqSymm
      (add_monotone _ _ _ _ ih (real_row_at f g (Syn.shift N) (Syn.shift x) (Syn.shift y) (var 0) h hlt))

/-! ### The two cleared comparisons of exponential terms -/

private theorem dyadic_le_power (r t m : PTm n) (hr : Γ ⊢[PRAAx] le two r) (htm : Γ ⊢[PRAAx] le t m) :
    Γ ⊢[PRAAx] le (unit t) (pw r m) :=
  le_trans (pw_le_pw_exp Common.one_le_two htm) (pw_le_pw m hr)

/-- Same index: `2^t · (m! c^m) · a^m ≤ (r a)^m · (m! c^m)` for `t ≤ m` and `r ≥ 2`. -/
theorem high_cleared (a c r t m : PTm n) (hr : Γ ⊢[PRAAx] le two r) (htm : Γ ⊢[PRAAx] le t m) :
    Γ ⊢[PRAAx] le (unit t*(fact m*pw c m)*pw a m) (one*pw (r*a) m*(fact m*pw c m)) := by
  have h := dyadic_le_power r t m hr htm
  have e := natEq (pw_mul_bases (Γ := Γ) r a m)
  ipra_le 𝔞 (pw a m) * 𝔞 (fact m) * 𝔞 (pw c m) * sl h with 𝔞 (fact m) * 𝔞 (pw c m) * e

/-- Shifted index: `2^t · ((t+j)! c^(t+j)) · a^j ≤ (r a)^(t+j) · (j! c^j)` for `j ≤ t`, `r ≥ 2`
and `2 t c ≤ a`. -/
theorem low_cleared (a c r t j : PTm n) (hr : Γ ⊢[PRAAx] le two r)
    (hlow : Γ ⊢[PRAAx] le (two*t*c) a) (hj : Γ ⊢[PRAAx] le j t) :
    Γ ⊢[PRAAx] le (unit t*(fact (t+j)*pw c (t+j))*pw a j) (one*pw (r*a) (t+j)*(fact j*pw c j)) := by
  have falling : Γ ⊢[PRAAx] le (fact (t+j)) (fact j*pw (two*t) t) :=
    le_trans (le_congr (congrAp2 factF (add_comm j t) (.eqRefl zero)) (.eqRefl _)
      (BinomialThree.fact_le_falling j t))
      (mul_le_mul_left (fact j) (pw_le_pw t (le_congr (.eqRefl _) (by ipra_ring) (add_le_add_right t hj))))
  have base : Γ ⊢[PRAAx] le (pw (two*t) t*pw c t) (pw a t) :=
    le_congr (pw_mul_bases (two*t) c t) (.eqRefl _) (pw_le_pw t hlow)
  have gain : Γ ⊢[PRAAx] le (unit t) (pw r (t+j)) := dyadic_le_power r t (t+j) hr (le_add_right t j)
  have ec := natEq (pw_add (Γ := Γ) c t j)
  have ea := natEq (pw_add (Γ := Γ) a t j)
  have era := natEq (pw_mul_bases (Γ := Γ) r a (t+j))
  ipra_le 𝔞 (fact (t+j)) * 𝔞 (pw c (t+j)) * 𝔞 (pw a j) * sl gain +
      𝔞 (pw r (t+j)) * 𝔞 (pw c t) * 𝔞 (pw c j) * 𝔞 (pw a j) * sl falling +
      𝔞 (pw r (t+j)) * 𝔞 (fact j) * 𝔞 (pw c j) * 𝔞 (pw a j) * sl base
    with 𝔞 (fact j) * 𝔞 (pw c j) * (era + 𝔞 (pw r (t+j)) * ea) -
      𝔞 (pw r (t+j)) * 𝔞 (fact (t+j)) * 𝔞 (pw a j) * ec

/-! ### The corresponding comparisons of real parts -/

private theorem scaled_term (a c t m : PTm n) (hc : Γ ⊢[PRAAx] le one c) :
    Γ ⊢[PRAAx] qmul (radiusPoint one (unit t)) (coefficient (radiusPoint a c) m) ≐
      radiusPoint (one*pw a m) (unit t*(fact m*pw c m)) :=
  (qmul_congr (.eqRefl _) (term_fraction a c m hc)).eqTrans
    (radius_multiply one (unit t) (pw a m) (fact m*pw c m) (unit_positive t)
      (positive_product _ _ (factorial_positive m) (GaussianPolynomialPerturbation.power_positive c m hc)))

/-- A term of index `m ≥ t` at `a/c` is at most `2^-t` times the term of the same index at
`r a/c`. -/
theorem high_term (a c r t m : PTm n) (hc : Γ ⊢[PRAAx] le one c) (hr : Γ ⊢[PRAAx] le two r)
    (htm : Γ ⊢[PRAAx] le t m) :
    Γ ⊢[PRAAx] rationalLE (fstT (coefficient (radiusPoint a c) m))
      (fstT (qmul (radiusPoint one (unit t)) (coefficient (radiusPoint (r*a) c) m))) :=
  let den := positive_product _ _ (factorial_positive (Γ := Γ) m) (GaussianPolynomialPerturbation.power_positive c m hc)
  rationalLE_congr (congrFst (term_fraction a c m hc)).eqSymm (congrFst (scaled_term (r*a) c t m hc)).eqSymm
    (radius_order _ _ _ _ den (positive_product _ _ (unit_positive t) den) (high_cleared a c r t m hr htm))

/-- A term of index `j ≤ t` at `a/c ≥ 2t` is at most `2^-t` times the term of index `t + j` at
`r a/c`. -/
theorem low_term (a c r t j : PTm n) (hc : Γ ⊢[PRAAx] le one c) (hr : Γ ⊢[PRAAx] le two r)
    (hlow : Γ ⊢[PRAAx] le (two*t*c) a) (hj : Γ ⊢[PRAAx] le j t) :
    Γ ⊢[PRAAx] rationalLE (fstT (coefficient (radiusPoint a c) j))
      (fstT (qmul (radiusPoint one (unit t)) (coefficient (radiusPoint (r*a) c) (t+j)))) :=
  rationalLE_congr (congrFst (term_fraction a c j hc)).eqSymm (congrFst (scaled_term (r*a) c t (t+j) hc)).eqSymm
    (radius_order _ _ _ _
      (positive_product _ _ (factorial_positive (Γ := Γ) j) (GaussianPolynomialPerturbation.power_positive c j hc))
      (positive_product _ _ (unit_positive t)
        (positive_product _ _ (factorial_positive (Γ := Γ) (t+j))
          (GaussianPolynomialPerturbation.power_positive c (t+j) hc)))
      (low_cleared a c r t j hr hlow hj))

/-! ### The comparison of the truncated exponentials -/

private theorem scaled_tail_entry (d q N i : PTm n) :
    Γ ⊢[PRAAx] inst2 (multiplyBody shiftedBody) i (pairT d (data q N)) ≐ qmul d (coefficient q (N+i)) :=
  (multiply_body_at shiftedBody d i (data q N)).eqTrans (qmul_congr (.eqRefl d) (body_at q N i))

private theorem low_rows (a c r t : PTm n) (hc : Γ ⊢[PRAAx] le one c) (hr : Γ ⊢[PRAAx] le two r)
    (hlow : Γ ⊢[PRAAx] le (two*t*c) a) :
    Γ ⊢[PRAAx] realRows scalarBody (multiplyBody shiftedBody) t (radiusPoint a c)
      (pairT (radiusPoint one (unit t)) (data (radiusPoint (r*a) c) t)) := by
  unfold realRows
  ipra_enter [hi] with [hc, hr, hlow]
  rw [scalar_body_at]
  exact rationalLE_congr (.eqRefl _) (congrFst (scaled_tail_entry _ _ _ _)).eqSymm
    (low_term _ _ _ _ (var 0) hc hr hlow (le_of_lt hi))

private theorem high_rows (a c r t k : PTm n) (hc : Γ ⊢[PRAAx] le one c) (hr : Γ ⊢[PRAAx] le two r) :
    Γ ⊢[PRAAx] realRows shiftedBody (multiplyBody shiftedBody) k (data (radiusPoint a c) t)
      (pairT (radiusPoint one (unit t)) (data (radiusPoint (r*a) c) t)) := by
  unfold realRows
  ipra_enter [hi] with [hc, hr]
  exact rationalLE_congr (congrFst (body_at _ _ _)).eqSymm (congrFst (scaled_tail_entry _ _ _ _)).eqSymm
    (high_term _ _ _ _ (_ + var 0) hc hr (le_add_right _ _))

/-- A block of consecutive terms of a positive truncated exponential is at most the whole
truncation through the end of the block. -/
theorem tail_le_prefix (q N k : PTm n) (hq : Γ ⊢[PRAAx] positive q) :
    Γ ⊢[PRAAx] rationalLE (fstT (tail q N k)) (fstT (scalarPrefix q (N+k))) :=
  rationalLE_congr (.eqRefl _)
    ((congrFst ((prefix_split q N k).eqTrans
      (GaussianRationalLinearProduct.qadd_commutative (scalarPrefix q N) (tail q N k)))).eqTrans (real_add _ _)).eqSymm
    (scalar_le_add _ _ (tail_canonical q N k).andE₂.andE₁ (positive_prefix q N hq).andE₂)

/-- `E_K(a/c) ≤ (2/2^t) · E_K(r a/c)` for `r ≥ 2`, `a/c ≥ 2t` and `K ≥ 2t`. The truncation order
`K` is arbitrary beyond `2t`; in particular it is not assumed to be large compared with `a/c`. -/
theorem contracted_prefix (a c r t K : PTm n) (hc : Γ ⊢[PRAAx] le one c) (hr : Γ ⊢[PRAAx] le two r)
    (hlow : Γ ⊢[PRAAx] le (two*t*c) a) (hK : Γ ⊢[PRAAx] le (two*t) K) :
    Γ ⊢[PRAAx] rationalLE (fstT (scalarPrefix (radiusPoint a c) K))
      (fstT (qmul (radiusPoint two (unit t)) (scalarPrefix (radiusPoint (r*a) c) K))) := by
  let y := radiusPoint a c
  let Y := radiusPoint (r*a) c
  let δ := radiusPoint one (unit t)
  let k := monus K t
  let E := scalarPrefix Y K
  have hD := unit_positive (Γ := Γ) t
  have hY : Γ ⊢[PRAAx] positive Y := actual_positive_fraction _ _ hc
  have hδ : Γ ⊢[PRAAx] positive δ := actual_positive_fraction _ _ hD
  have hE : Γ ⊢[PRAAx] positive E := positive_prefix Y K hY
  have address : Γ ⊢[PRAAx] K ≐ t+k := eq_add_of_le (by ipra_le sl hK + 𝔞 t)
  -- the two parts of the left side
  have low : Γ ⊢[PRAAx] rationalLE (fstT (scalarPrefix y t)) (fstT (qmul δ (tail Y t t))) :=
    rationalLE_congr (.eqRefl _) (congrFst (sum_multiply shiftedBody δ t (data Y t)))
      (real_sum_monotone _ _ t _ _ (low_rows a c r t hc hr hlow))
  have high : Γ ⊢[PRAAx] rationalLE (fstT (tail y t k)) (fstT (qmul δ (tail Y t k))) :=
    rationalLE_congr (.eqRefl _) (congrFst (sum_multiply shiftedBody δ k (data Y t)))
      (real_sum_monotone _ _ k _ _ (high_rows a c r t k hc hr))
  -- both blocks on the right are parts of the same truncation
  have lowE := transitive low (scale_monotone δ _ E hδ (positive_suffix Y t t hY) hE
    (transitive (tail_le_prefix Y t t hY) (prefix_real_mono Y (t+t) K hY (le_congr (by ipra_ring) (.eqRefl _) hK))))
  have highE := transitive high (scale_monotone δ _ E hδ (positive_suffix Y t k hY) hE
    (rationalLE_congr (.eqRefl _)
      (congrFst (GaussianRationalFiniteSum.sum_index_congr scalarBody address.eqSymm (.eqRefl Y)))
      (tail_le_prefix Y t k hY)))
  exact rationalLE_congr
    ((congrFst ((GaussianRationalFiniteSum.sum_index_congr scalarBody address (.eqRefl y)).eqTrans
      (prefix_split y t k))).eqTrans (real_add _ _)).eqSymm
    ((real_add _ _).eqSymm.eqTrans (congrFst
      ((qadd_congr (qmul_commutative δ E) (qmul_commutative δ E)).eqTrans
        ((qmul_add E δ δ).eqSymm.eqTrans
          ((qmul_congr (.eqRefl E) ((radius_add_same one one (unit t) hD).eqTrans
            (radius_congr (by ipra_ring) (.eqRefl _)))).eqTrans (qmul_commutative E _))))))
    (add_monotone _ _ _ _ lowE highE)

#print axioms real_sum_monotone
#print axioms contracted_prefix

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.FinitePolePilotDecay
