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
  apply Prf.impE _ hi
  simpa only [realRows,Fm.subst_imp,subst_lt,RationalArgmin.subst_rationalLE,subst_fstT,subst_inst2,
    Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift] using h.allE i

private def sumLaw (f g : PTm 2) (N x y j : PTm n) : Fm PTm n :=
  le j N ⟶ rationalLE (fstT (sum f j x)) (fstT (sum g j y))
ipra_subst sumLaw [subst_sum]

/-- If every term of one finite sum has real part at most that of the corresponding term of
another, the same holds for the two sums. -/
theorem real_sum_monotone (f g : PTm 2) (N x y : PTm n) (h : Γ ⊢[PRAAx] realRows f g N x y) :
    Γ ⊢[PRAAx] rationalLE (fstT (sum f N x)) (fstT (sum g N y)) := by
  have shifted : Γ.map Fm.shift ⊢[PRAAx] realRows f g (Syn.shift N) (Syn.shift x) (Syn.shift y) := by
    simpa only [Fm.shift,subst_realRows,Syn.shift] using h.shift
  have all : Γ ⊢[PRAAx] .all (sumLaw f g (Syn.shift N) (Syn.shift x) (Syn.shift y) (var 0)) := by
    ipra_qfind (by simp [sumLaw,rationalLE,Fm.QF,le_QF]) [subst_sumLaw]
    · apply Prf.impI
      exact rationalLE_congr (congrFst (GaussianRationalFiniteSum.sum_zero f x)).eqSymm
        (congrFst (GaussianRationalFiniteSum.sum_zero g y)).eqSymm
        (reflexive (fstT qzero))
    · unfold sumLaw
      ipra_enter [top] with [available := shifted.wk] using [subst_sumLaw]
      let Δ := le (succ (var 0)) (Syn.shift N) ::
        sumLaw f g (Syn.shift N) (Syn.shift x) (Syn.shift y) (var 0) :: Γ.map Fm.shift
      have entry := real_row_at f g (Syn.shift N) (Syn.shift x) (Syn.shift y) (var 0) available top
      have previous : Δ ⊢[PRAAx] sumLaw f g (Syn.shift N) (Syn.shift x) (Syn.shift y) (var 0) := Prf.hyp1
      have ih := previous.impE (le_trans (le_succ_self (var 0)) top)
      have left := (congrFst (GaussianRationalFiniteSum.sum_succ (Γ := Δ) f (var 0) (Syn.shift x))).eqTrans (real_add _ _)
      have right := (congrFst (GaussianRationalFiniteSum.sum_succ (Γ := Δ) g (var 0) (Syn.shift y))).eqTrans (real_add _ _)
      exact rationalLE_congr left.eqSymm right.eqSymm (add_monotone _ _ _ _ ih entry)
  have final : Γ ⊢[PRAAx] sumLaw f g N x y N := by
    ipra_simpa_inst [subst_sumLaw] using all.allE N
  exact final.impE (le_refl N)

/-! ### The two cleared comparisons of exponential terms -/

private theorem dyadic_le_power (r t m : PTm n) (hr : Γ ⊢[PRAAx] le two r) (htm : Γ ⊢[PRAAx] le t m) :
    Γ ⊢[PRAAx] le (unit t) (pw r m) :=
  le_trans (pw_le_pw_exp Common.one_le_two htm) (pw_le_pw m hr)

/-- Same index: `2^t · (m! c^m) · a^m ≤ (r a)^m · (m! c^m)` for `t ≤ m` and `r ≥ 2`. -/
theorem high_cleared (a c r t m : PTm n) (hr : Γ ⊢[PRAAx] le two r) (htm : Γ ⊢[PRAAx] le t m) :
    Γ ⊢[PRAAx] le (unit t*(fact m*pw c m)*pw a m) (one*pw (r*a) m*(fact m*pw c m)) := by
  let X := pw a m*(fact m*pw c m)
  have scaled : Γ ⊢[PRAAx] le (unit t*X) (pw r m*X) := mul_le_mul_right X (dyadic_le_power r t m hr htm)
  have target : Γ ⊢[PRAAx] pw r m*X ≐ one*pw (r*a) m*(fact m*pw c m) :=
    (show Γ ⊢[PRAAx] pw r m*X ≐ one*(pw r m*pw a m)*(fact m*pw c m) by dsimp only [X]; ipra_ring).eqTrans
      (congrMul (congrMul (.eqRefl one) (pw_mul_bases r a m).eqSymm) (.eqRefl _))
  exact le_congr (by dsimp only [X]; ipra_ring) target scaled

/-- Shifted index: `2^t · ((t+j)! c^(t+j)) · a^j ≤ (r a)^(t+j) · (j! c^j)` for `j ≤ t`, `r ≥ 2`
and `2 t c ≤ a`. -/
theorem low_cleared (a c r t j : PTm n) (hr : Γ ⊢[PRAAx] le two r)
    (hlow : Γ ⊢[PRAAx] le (two*t*c) a) (hj : Γ ⊢[PRAAx] le j t) :
    Γ ⊢[PRAAx] le (unit t*(fact (t+j)*pw c (t+j))*pw a j) (one*pw (r*a) (t+j)*(fact j*pw c j)) := by
  have index : Γ ⊢[PRAAx] le (j+t) (two*t) :=
    le_congr (.eqRefl _) (by ipra_ring) (add_le_add_right t hj)
  have falling : Γ ⊢[PRAAx] le (fact (t+j)) (fact j*pw (two*t) t) :=
    le_trans (le_congr (congrAp2 factF (add_comm j t) (.eqRefl zero)) (.eqRefl _)
      (BinomialThree.fact_le_falling j t)) (mul_le_mul_left (fact j) (pw_le_pw t index))
  have base : Γ ⊢[PRAAx] le (pw (two*t) t*pw c t) (pw a t) :=
    le_congr (pw_mul_bases (two*t) c t) (.eqRefl _) (pw_le_pw t hlow)
  have denominator : Γ ⊢[PRAAx] le (fact (t+j)*pw c (t+j)) (fact j*pw a t*pw c j) := by
    have first : Γ ⊢[PRAAx] le (fact (t+j)*(pw c t*pw c j)) (fact j*pw (two*t) t*(pw c t*pw c j)) :=
      mul_le_mul_right (pw c t*pw c j) falling
    have second : Γ ⊢[PRAAx] le (fact j*pw c j*(pw (two*t) t*pw c t)) (fact j*pw c j*pw a t) :=
      mul_le_mul_left (fact j*pw c j) base
    exact le_trans (le_congr (congrMul (.eqRefl _) (pw_add c t j).eqSymm) (by ipra_ring) first)
      (le_congr (.eqRefl _) (by ipra_ring) second)
  have gain : Γ ⊢[PRAAx] le (unit t) (pw r (t+j)) := dyadic_le_power r t (t+j) hr (le_add_right t j)
  have first : Γ ⊢[PRAAx] le (unit t*(fact (t+j)*pw c (t+j))) (pw r (t+j)*(fact (t+j)*pw c (t+j))) :=
    mul_le_mul_right _ gain
  have second : Γ ⊢[PRAAx] le (pw r (t+j)*(fact (t+j)*pw c (t+j))) (pw r (t+j)*(fact j*pw a t*pw c j)) :=
    mul_le_mul_left _ denominator
  have whole := mul_le_mul_right (pw a j) (le_trans first second)
  have target : Γ ⊢[PRAAx] pw r (t+j)*(fact j*pw a t*pw c j)*pw a j ≐ one*pw (r*a) (t+j)*(fact j*pw c j) :=
    (show Γ ⊢[PRAAx] pw r (t+j)*(fact j*pw a t*pw c j)*pw a j ≐
        one*(pw r (t+j)*(pw a t*pw a j))*(fact j*pw c j) by ipra_ring).eqTrans
      (congrMul (congrMul (.eqRefl one) ((congrMul (.eqRefl _) (pw_add a t j).eqSymm).eqTrans
        (pw_mul_bases r a (t+j)).eqSymm)) (.eqRefl _))
  exact le_congr (.eqRefl _) target whole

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
      (fstT (qmul (radiusPoint one (unit t)) (coefficient (radiusPoint (r*a) c) m))) := by
  have den := positive_product _ _ (factorial_positive (Γ := Γ) m) (GaussianPolynomialPerturbation.power_positive c m hc)
  exact rationalLE_congr (congrFst (term_fraction a c m hc)).eqSymm (congrFst (scaled_term (r*a) c t m hc)).eqSymm
    (radius_order _ _ _ _ den (positive_product _ _ (unit_positive t) den) (high_cleared a c r t m hr htm))

/-- A term of index `j ≤ t` at `a/c ≥ 2t` is at most `2^-t` times the term of index `t + j` at
`r a/c`. -/
theorem low_term (a c r t j : PTm n) (hc : Γ ⊢[PRAAx] le one c) (hr : Γ ⊢[PRAAx] le two r)
    (hlow : Γ ⊢[PRAAx] le (two*t*c) a) (hj : Γ ⊢[PRAAx] le j t) :
    Γ ⊢[PRAAx] rationalLE (fstT (coefficient (radiusPoint a c) j))
      (fstT (qmul (radiusPoint one (unit t)) (coefficient (radiusPoint (r*a) c) (t+j)))) := by
  have small := positive_product _ _ (factorial_positive (Γ := Γ) j) (GaussianPolynomialPerturbation.power_positive c j hc)
  have large := positive_product _ _ (factorial_positive (Γ := Γ) (t+j))
    (GaussianPolynomialPerturbation.power_positive c (t+j) hc)
  exact rationalLE_congr (congrFst (term_fraction a c j hc)).eqSymm (congrFst (scaled_term (r*a) c t (t+j) hc)).eqSymm
    (radius_order _ _ _ _ small (positive_product _ _ (unit_positive t) large) (low_cleared a c r t j hr hlow hj))

/-! ### The comparison of the truncated exponentials -/

private theorem scaled_tail_entry (d q N i : PTm n) :
    Γ ⊢[PRAAx] inst2 (multiplyBody shiftedBody) i (pairT d (data q N)) ≐ qmul d (coefficient q (N+i)) :=
  (multiply_body_at shiftedBody d i (data q N)).eqTrans (qmul_congr (.eqRefl d) (body_at q N i))

private theorem low_rows (a c r t : PTm n) (hc : Γ ⊢[PRAAx] le one c) (hr : Γ ⊢[PRAAx] le two r)
    (hlow : Γ ⊢[PRAAx] le (two*t*c) a) :
    Γ ⊢[PRAAx] realRows scalarBody (multiplyBody shiftedBody) t (radiusPoint a c)
      (pairT (radiusPoint one (unit t)) (data (radiusPoint (r*a) c) t)) := by
  refine .allI (.impI ?_)
  let Δ := lt (var 0) (Syn.shift t) :: Γ.map Fm.shift
  have hc' : Δ ⊢[PRAAx] le one (Syn.shift c) := by simpa [Fm.shift,Syn.shift,one] using hc.shift.wk
  have hr' : Δ ⊢[PRAAx] le two (Syn.shift r) := by simpa [Fm.shift,Syn.shift,one,two] using hr.shift.wk
  have hlow' : Δ ⊢[PRAAx] le (two*Syn.shift t*Syn.shift c) (Syn.shift a) := by
    simpa [Fm.shift,Syn.shift,one,two] using hlow.shift.wk
  have term := low_term (Syn.shift a) (Syn.shift c) (Syn.shift r) (Syn.shift t) (var 0) hc' hr' hlow'
    (le_of_lt Prf.hyp0)
  have read := scaled_tail_entry (Γ := Δ) (radiusPoint one (unit (Syn.shift t)))
    (radiusPoint (Syn.shift r*Syn.shift a) (Syn.shift c)) (Syn.shift t) (var 0)
  have goal := rationalLE_congr (.eqRefl _) (congrFst read).eqSymm term
  simpa [Δ,Syn.shift,subst_pairT,subst_data,subst_radiusPoint,subst_unit,scalar_body_at,coefficient,one,two] using goal

private theorem high_rows (a c r t k : PTm n) (hc : Γ ⊢[PRAAx] le one c) (hr : Γ ⊢[PRAAx] le two r) :
    Γ ⊢[PRAAx] realRows shiftedBody (multiplyBody shiftedBody) k (data (radiusPoint a c) t)
      (pairT (radiusPoint one (unit t)) (data (radiusPoint (r*a) c) t)) := by
  refine .allI (.impI ?_)
  let Δ := lt (var 0) (Syn.shift k) :: Γ.map Fm.shift
  have hc' : Δ ⊢[PRAAx] le one (Syn.shift c) := by simpa [Fm.shift,Syn.shift,one] using hc.shift.wk
  have hr' : Δ ⊢[PRAAx] le two (Syn.shift r) := by simpa [Fm.shift,Syn.shift,one,two] using hr.shift.wk
  have term := high_term (Syn.shift a) (Syn.shift c) (Syn.shift r) (Syn.shift t) (Syn.shift t+var 0) hc' hr'
    (le_add_right (Syn.shift t) (var 0))
  have left := body_at (Γ := Δ) (radiusPoint (Syn.shift a) (Syn.shift c)) (Syn.shift t) (var 0)
  have read := scaled_tail_entry (Γ := Δ) (radiusPoint one (unit (Syn.shift t)))
    (radiusPoint (Syn.shift r*Syn.shift a) (Syn.shift c)) (Syn.shift t) (var 0)
  have goal := rationalLE_congr (congrFst left).eqSymm (congrFst read).eqSymm term
  simpa [Δ,Syn.shift,subst_pairT,subst_data,subst_radiusPoint,subst_unit,one,two] using goal

/-- A block of consecutive terms of a positive truncated exponential is at most the whole
truncation through the end of the block. -/
theorem tail_le_prefix (q N k : PTm n) (hq : Γ ⊢[PRAAx] positive q) :
    Γ ⊢[PRAAx] rationalLE (fstT (tail q N k)) (fstT (scalarPrefix q (N+k))) := by
  have rep : Γ ⊢[PRAAx] fstT (scalarPrefix q (N+k)) ≐
      RationalArithmetic.add (fstT (tail q N k)) (fstT (scalarPrefix q N)) :=
    (congrFst ((prefix_split q N k).eqTrans
      (GaussianRationalLinearProduct.qadd_commutative (scalarPrefix q N) (tail q N k)))).eqTrans (real_add _ _)
  exact rationalLE_congr (.eqRefl _) rep.eqSymm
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
  have htK : Γ ⊢[PRAAx] le t K :=
    le_trans (le_of_eq_add (d := t) (by ipra_ring)) hK
  have address : Γ ⊢[PRAAx] K ≐ t+k := eq_add_of_le htK
  have doubled : Γ ⊢[PRAAx] le (t+t) K := le_congr (by ipra_ring) (.eqRefl _) hK
  -- the two parts of the left side
  have low : Γ ⊢[PRAAx] rationalLE (fstT (scalarPrefix y t)) (fstT (qmul δ (tail Y t t))) :=
    rationalLE_congr (.eqRefl _) (congrFst (sum_multiply shiftedBody δ t (data Y t)))
      (real_sum_monotone _ _ t _ _ (low_rows a c r t hc hr hlow))
  have high : Γ ⊢[PRAAx] rationalLE (fstT (tail y t k)) (fstT (qmul δ (tail Y t k))) :=
    rationalLE_congr (.eqRefl _) (congrFst (sum_multiply shiftedBody δ k (data Y t)))
      (real_sum_monotone _ _ k _ _ (high_rows a c r t k hc hr))
  -- both blocks on the right are parts of the same truncation
  have firstBlock : Γ ⊢[PRAAx] rationalLE (fstT (tail Y t t)) (fstT E) :=
    transitive (tail_le_prefix Y t t hY) (prefix_real_mono Y (t+t) K hY doubled)
  have secondBlock : Γ ⊢[PRAAx] rationalLE (fstT (tail Y t k)) (fstT E) :=
    rationalLE_congr (.eqRefl _)
      (congrFst (GaussianRationalFiniteSum.sum_index_congr scalarBody address.eqSymm (.eqRefl Y)))
      (tail_le_prefix Y t k hY)
  have lowE := transitive low (scale_monotone δ _ E hδ (positive_suffix Y t t hY) hE firstBlock)
  have highE := transitive high (scale_monotone δ _ E hδ (positive_suffix Y t k hY) hE secondBlock)
  have split := (congrFst ((GaussianRationalFiniteSum.sum_index_congr scalarBody address (.eqRefl y)).eqTrans
    (prefix_split y t k))).eqTrans (real_add _ _)
  have twice : Γ ⊢[PRAAx] qadd (qmul δ E) (qmul δ E) ≐ qmul (radiusPoint two (unit t)) E :=
    (qadd_congr (qmul_commutative δ E) (qmul_commutative δ E)).eqTrans
      ((qmul_add E δ δ).eqSymm.eqTrans
        ((qmul_congr (.eqRefl E) ((radius_add_same one one (unit t) hD).eqTrans
          (radius_congr (by ipra_ring) (.eqRefl _)))).eqTrans (qmul_commutative E _)))
  exact rationalLE_congr split.eqSymm ((real_add _ _).eqSymm.eqTrans (congrFst twice))
    (add_monotone _ _ _ _ lowE highE)

#print axioms real_sum_monotone
#print axioms contracted_prefix

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.FinitePolePilotDecay
