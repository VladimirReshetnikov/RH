import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SourceCoefficientReductionPivotPrefix
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.GaussianRationalPartialReindex

/-!
# The convolution of a filling fold at every degree, and its comparison under a shift of degrees

The fold `fillingPolynomial F b (succ d)` multiplies the buffer of the first `d` columns by the
buffer of column `d`. Its coefficient of degree `e` is the Cauchy sum
`degreeConvolution P Q N M e` of the two factor buffers.

Statements, for arbitrary terms in an arbitrary context:

* `convolution_beyond`: the Cauchy sum is zero at every degree above `N + M`;
* `filling_coefficient_convolution`: the coefficient of degree `e` of the fold of `d + 1` columns is
  the Cauchy sum of the fold of `d` columns and of column `d`, for every `e` (above the horizon
  both sides are zero);
* `convolution_shift`: let two pairs of buffers `P, Q` (the parent) and `P', Q'` (the child) and
  shifts `a`, `c` be given. If every split of the parent degree `e' + (a + c)` with two nonzero
  factor coefficients is the shift by `(a, c)` of a split of `e'` with the same two coefficients
  (`parentSplits`), and every split of the child degree `e'` with two nonzero factor coefficients
  shifts to a split of the parent degree with the same two coefficients (`childSplits`), then the
  two Cauchy sums are the same code.

The two hypotheses of `convolution_shift` are bounded formulas; they are not proved here for any
buffers.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceCoefficientReductionPivotConvolution

open_ipra
open LeanProofs.ConciseIPRA.PTm (succ)
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.GaussianRationalHorner (qzero qmul subst_qzero)
open LeanProofs.IPRA.Analysis.GaussianRationalSyntheticDivision
  (qzero_canonical qmul_congr qmul_zero_left qmul_zero_right)
open LeanProofs.IPRA.Analysis.GaussianRationalLowCoefficientConvolution
  (exponentCoefficient subst_exponentCoefficient exponent_inside exponent_outside data subst_data
    getP getQ getN getM getE)
open LeanProofs.IPRA.Analysis.GaussianRationalDegreeConvolution (degreeTerm subst_degreeTerm degreeConvolution)
open LeanProofs.IPRA.Analysis.GaussianRationalMatrixFiniteSums (zeroTerms sum_zero_of_terms)
open LeanProofs.IPRA.Analysis.GaussianRationalPartialReindex (crossed rowSupport columnSupport partial_reindex_sum)
open LeanProofs.IPRA.Analysis.GaussianTranslatedNonconstant (recode recode_congr recode_eq)
open LeanProofs.IPRA.Foundations.BoundedFormulas (subst_up_shift')
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open SourceCoefficientReductionPivotPrefix (columnMinor columnDegree)
open TerminalFillingPolynomialProduct
  (fillingPolynomial fillingHorizon filling_horizon_succ filling_coefficient_succ)

open private degreeBody degree_body_at term_inside term_after from
  IPRADerivations.Analysis.Polynomials.Products.Convolution.GaussianRationalDegreeConvolution
open private inverseFrom from
  IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.GaussianRationalPartialReindex

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## The summands of the Cauchy sum -/

private theorem coefficient_congr (C N : PTm n) {e e' : PTm n} (h : Γ ⊢[PRAAx] e ≐ e') :
    Γ ⊢[PRAAx] exponentCoefficient C N e ≐ exponentCoefficient C N e' := by
  ipra_congr (exponentCoefficient (var 0) (var 1) (var 2) : PTm 3) with [.eqRefl C, .eqRefl N, h]
    using [subst_exponentCoefficient]

/-- A summand whose split fits the degree is the product of the two factor coefficients. -/
private theorem term_factor (P Q N M e i : PTm n) (hi : Γ ⊢[PRAAx] le i N) (he : Γ ⊢[PRAAx] le i e) :
    Γ ⊢[PRAAx] degreeTerm P Q N M e i ≐
      qmul (exponentCoefficient P N i) (exponentCoefficient Q M (monus e i)) :=
  (term_inside P Q N M e i he).eqTrans (qmul_congr (exponent_inside P N i hi).eqSymm (.eqRefl _))

/-- A nonzero summand has a split that fits the degree and two nonzero factor coefficients. -/
private theorem term_live (P Q N M e i : PTm n) (hi : Γ ⊢[PRAAx] le i N)
    (h : Γ ⊢[PRAAx] neg (degreeTerm P Q N M e i ≐ qzero)) :
    Γ ⊢[PRAAx] le i e ⋏ (neg (exponentCoefficient P N i ≐ qzero) ⋏
      neg (exponentCoefficient Q M (monus e i) ≐ qzero)) := by
  have bound : Γ ⊢[PRAAx] le i e :=
    .orE (lt_or_le e i) (.botE _ (.impE h.wk (term_after P Q N M e i Prf.hyp0))) Prf.hyp0
  have factor := term_factor P Q N M e i hi bound
  exact .andI bound (.andI
    (.impI (.impE h.wk (factor.wk.eqTrans ((qmul_congr Prf.hyp0 (.eqRefl _)).eqTrans (qmul_zero_left _)))))
    (.impI (.impE h.wk (factor.wk.eqTrans ((qmul_congr (.eqRefl _) Prf.hyp0).eqTrans (qmul_zero_right _))))))

/-- Above the product horizon every summand is zero. -/
private theorem term_beyond (P Q N M e i : PTm n) (hi : Γ ⊢[PRAAx] le i N) (he : Γ ⊢[PRAAx] lt (N + M) e) :
    Γ ⊢[PRAAx] degreeTerm P Q N M e i ≐ qzero := by
  refine .orE (lt_or_le e i) (term_after P Q N M e i Prf.hyp0) ?_
  have split : (le i e) :: Γ ⊢[PRAAx] le i e := Prf.hyp0
  have hA := eq_add_of_le he.wk (Γ := (le i e) :: Γ)
  have hB := eq_add_of_le hi.wk (Γ := (le i e) :: Γ)
  have hC := eq_add_of_le split
  have out : (le i e) :: Γ ⊢[PRAAx] lt M (monus e i) := by
    apply le_of_eq_add (d := monus N i + monus e (succ (N + M)))
    ipra_lc natEq hA + natEq hB - natEq hC
  exact (term_inside P Q N M e i split).eqTrans
    ((qmul_congr (.eqRefl _) (exponent_outside Q M (monus e i) out)).eqTrans (qmul_zero_right _))

/-- The Cauchy sum is zero at every degree above the product horizon. -/
theorem convolution_beyond (P Q N M e : PTm n) (he : Γ ⊢[PRAAx] lt (N + M) e) :
    Γ ⊢[PRAAx] degreeConvolution P Q N M e ≐ qzero := by
  refine sum_zero_of_terms degreeBody (succ N) (data P Q N M e) ?_
  unfold zeroTerms
  ipra_enter [hi] with [he] using [subst_data, ConciseIPRA.PTm.subst_succ, PTm.subst_add]
  exact (degree_body_at _ _ _ _ _ (var 0)).eqTrans
    (term_beyond _ _ _ _ _ (var 0) (Order.le_of_lt_succ hi) he)

/-- The coefficient of degree `e` of the fold of `d + 1` columns is the Cauchy sum of the fold of
`d` columns and of column `d`, at every degree `e`. -/
theorem filling_coefficient_convolution (F b d e : PTm n) :
    Γ ⊢[PRAAx] exponentCoefficient (fillingPolynomial F b (succ d)) (fillingHorizon F b (succ d)) e ≐
      degreeConvolution (fillingPolynomial F b d) (columnMinor (entry F d) b) (fillingHorizon F b d)
        (columnDegree (entry F d) b) e := by
  have horizonStep : Γ ⊢[PRAAx] fillingHorizon F b (succ d) ≐
      fillingHorizon F b d + columnDegree (entry F d) b := filling_horizon_succ F b d
  refine .orE (lt_or_le (fillingHorizon F b (succ d)) e) ?_ ?_
  · exact (exponent_outside _ _ _ Prf.hyp0).eqTrans
      (convolution_beyond _ _ _ _ e (lt_congr horizonStep.wk (.eqRefl _) Prf.hyp0)).eqSymm
  · exact filling_coefficient_succ F b d e Prf.hyp0

/-! ## The two hypotheses of the comparison -/

/-- Every split `i` of the parent degree `e' + (a + c)` with two nonzero factor coefficients has
`a ≤ i` and `c ≤ e - i`, and its two coefficients are the child coefficients at `i - a` and
`(e - i) - c`. -/
def parentSplits (P Q N M P' Q' N' M' e' a c : PTm n) : Fm PTm n :=
  .all (lt (var 0) (succ (Syn.shift (e' + (a + c)))) ⟶
    neg (exponentCoefficient (Syn.shift P) (Syn.shift N) (var 0) ≐ qzero) ⟶
    neg (exponentCoefficient (Syn.shift Q) (Syn.shift M) (monus (Syn.shift (e' + (a + c))) (var 0)) ≐ qzero) ⟶
    (le (Syn.shift a) (var 0) ⋏ (le (Syn.shift c) (monus (Syn.shift (e' + (a + c))) (var 0)) ⋏
      ((exponentCoefficient (Syn.shift P) (Syn.shift N) (var 0) ≐
          exponentCoefficient (Syn.shift P') (Syn.shift N') (monus (var 0) (Syn.shift a))) ⋏
        (exponentCoefficient (Syn.shift Q) (Syn.shift M) (monus (Syn.shift (e' + (a + c))) (var 0)) ≐
          exponentCoefficient (Syn.shift Q') (Syn.shift M')
            (monus (monus (Syn.shift (e' + (a + c))) (var 0)) (Syn.shift c)))))))

/-- Every split `i'` of the child degree `e'` with two nonzero factor coefficients has the same two
coefficients as the parent at `i' + a` and `(e' - i') + c`. -/
def childSplits (P Q N M P' Q' N' M' e' a c : PTm n) : Fm PTm n :=
  .all (lt (var 0) (succ (Syn.shift e')) ⟶
    neg (exponentCoefficient (Syn.shift P') (Syn.shift N') (var 0) ≐ qzero) ⟶
    neg (exponentCoefficient (Syn.shift Q') (Syn.shift M') (monus (Syn.shift e') (var 0)) ≐ qzero) ⟶
    ((exponentCoefficient (Syn.shift P) (Syn.shift N) (var 0 + Syn.shift a) ≐
        exponentCoefficient (Syn.shift P') (Syn.shift N') (var 0)) ⋏
      (exponentCoefficient (Syn.shift Q) (Syn.shift M) (monus (Syn.shift e') (var 0) + Syn.shift c) ≐
        exponentCoefficient (Syn.shift Q') (Syn.shift M') (monus (Syn.shift e') (var 0)))))

ipra_subst parentSplits [subst_up_shift', subst_lt, subst_le, subst_neg, subst_exponentCoefficient, subst_qzero,
  PTm.subst_monus, PTm.subst_add, ConciseIPRA.PTm.subst_succ]
ipra_subst childSplits [subst_up_shift', subst_lt, subst_le, subst_neg, subst_exponentCoefficient, subst_qzero,
  PTm.subst_monus, PTm.subst_add, ConciseIPRA.PTm.subst_succ]

/-- Read `parentSplits` at one split. -/
theorem parent_splits_at (P Q N M P' Q' N' M' e' a c i : PTm n)
    (h : Γ ⊢[PRAAx] parentSplits P Q N M P' Q' N' M' e' a c)
    (hi : Γ ⊢[PRAAx] lt i (succ (e' + (a + c))))
    (hP : Γ ⊢[PRAAx] neg (exponentCoefficient P N i ≐ qzero))
    (hQ : Γ ⊢[PRAAx] neg (exponentCoefficient Q M (monus (e' + (a + c)) i) ≐ qzero)) :
    Γ ⊢[PRAAx] le a i ⋏ (le c (monus (e' + (a + c)) i) ⋏
      ((exponentCoefficient P N i ≐ exponentCoefficient P' N' (monus i a)) ⋏
        (exponentCoefficient Q M (monus (e' + (a + c)) i) ≐
          exponentCoefficient Q' M' (monus (monus (e' + (a + c)) i) c)))) := by
  ipra_elim h at i with [hi, hP, hQ] using [parentSplits, subst_exponentCoefficient, subst_qzero, subst_neg,
    PTm.subst_monus, PTm.subst_add, ConciseIPRA.PTm.subst_succ]

/-- Read `childSplits` at one split. -/
theorem child_splits_at (P Q N M P' Q' N' M' e' a c i : PTm n)
    (h : Γ ⊢[PRAAx] childSplits P Q N M P' Q' N' M' e' a c)
    (hi : Γ ⊢[PRAAx] lt i (succ e'))
    (hP : Γ ⊢[PRAAx] neg (exponentCoefficient P' N' i ≐ qzero))
    (hQ : Γ ⊢[PRAAx] neg (exponentCoefficient Q' M' (monus e' i) ≐ qzero)) :
    Γ ⊢[PRAAx] (exponentCoefficient P N (i + a) ≐ exponentCoefficient P' N' i) ⋏
      (exponentCoefficient Q M (monus e' i + c) ≐ exponentCoefficient Q' M' (monus e' i)) := by
  ipra_elim h at i with [hi, hP, hQ] using [childSplits, subst_exponentCoefficient, subst_qzero, subst_neg,
    PTm.subst_monus, PTm.subst_add, ConciseIPRA.PTm.subst_succ]

/-! ## The two summands at corresponding splits -/

/-- A nonzero child summand at `j` is the parent summand at `j + a`. -/
private theorem parent_term_of_child (P Q N M P' Q' N' M' e' a c j : PTm n)
    (child : Γ ⊢[PRAAx] childSplits P Q N M P' Q' N' M' e' a c)
    (hj : Γ ⊢[PRAAx] le j N') (hin : Γ ⊢[PRAAx] le (j + a) N)
    (live : Γ ⊢[PRAAx] neg (degreeTerm P' Q' N' M' e' j ≐ qzero)) :
    Γ ⊢[PRAAx] degreeTerm P Q N M (e' + (a + c)) (j + a) ≐ degreeTerm P' Q' N' M' e' j := by
  have parts := term_live P' Q' N' M' e' j hj live
  have split := child_splits_at P Q N M P' Q' N' M' e' a c j child (Order.lt_succ_of_le parts.andE₁)
    parts.andE₂.andE₁ parts.andE₂.andE₂
  have hje := eq_add_of_le parts.andE₁
  have bound : Γ ⊢[PRAAx] le (j + a) (e' + (a + c)) := by
    apply le_of_eq_add (d := monus e' j + c)
    ipra_lc natEq hje
  have whole : Γ ⊢[PRAAx] e' + (a + c) ≐ (monus e' j + c) + (j + a) := by ipra_lc natEq hje
  have rest : Γ ⊢[PRAAx] monus (e' + (a + c)) (j + a) ≐ monus e' j + c :=
    (congrMonus whole (.eqRefl _)).eqTrans (add_monus _ _)
  exact (term_factor P Q N M (e' + (a + c)) (j + a) hin bound).eqTrans
    ((qmul_congr split.andE₁ ((coefficient_congr Q M rest).eqTrans split.andE₂)).eqTrans
      (term_factor P' Q' N' M' e' j hj parts.andE₁).eqSymm)

/-- A nonzero parent summand at `j + a` is the child summand at `j`. -/
private theorem child_term_of_parent (P Q N M P' Q' N' M' e' a c j : PTm n)
    (parent : Γ ⊢[PRAAx] parentSplits P Q N M P' Q' N' M' e' a c)
    (hj : Γ ⊢[PRAAx] le j N') (hin : Γ ⊢[PRAAx] le (j + a) N)
    (live : Γ ⊢[PRAAx] neg (degreeTerm P Q N M (e' + (a + c)) (j + a) ≐ qzero)) :
    Γ ⊢[PRAAx] degreeTerm P Q N M (e' + (a + c)) (j + a) ≐ degreeTerm P' Q' N' M' e' j := by
  have parts := term_live P Q N M (e' + (a + c)) (j + a) hin live
  have split := parent_splits_at P Q N M P' Q' N' M' e' a c (j + a) parent (Order.lt_succ_of_le parts.andE₁)
    parts.andE₂.andE₁ parts.andE₂.andE₂
  have hA := eq_add_of_le parts.andE₁
  have hB := eq_add_of_le split.andE₂.andE₁
  have whole : Γ ⊢[PRAAx] e' ≐ monus (monus (e' + (a + c)) (j + a)) c + j := by
    ipra_lc natEq hA + natEq hB
  have bound : Γ ⊢[PRAAx] le j e' := le_of_eq_add (whole.eqTrans (add_comm _ _))
  have rest : Γ ⊢[PRAAx] monus e' j ≐ monus (monus (e' + (a + c)) (j + a)) c :=
    (congrMonus whole (.eqRefl _)).eqTrans (add_monus _ _)
  exact (term_factor P Q N M (e' + (a + c)) (j + a) hin parts.andE₁).eqTrans
    ((qmul_congr (split.andE₂.andE₂.andE₁.eqTrans (coefficient_congr P' N' (add_monus j a)))
        (split.andE₂.andE₂.andE₂.eqTrans (coefficient_congr Q' M' rest.eqSymm))).eqTrans
      (term_factor P' Q' N' M' e' j hj bound).eqSymm)

/-- The parent summand at `j + a` is the child summand at `j`. -/
private theorem terms_agree (P Q N M P' Q' N' M' e' a c j : PTm n)
    (parent : Γ ⊢[PRAAx] parentSplits P Q N M P' Q' N' M' e' a c)
    (child : Γ ⊢[PRAAx] childSplits P Q N M P' Q' N' M' e' a c)
    (hj : Γ ⊢[PRAAx] le j N') (hin : Γ ⊢[PRAAx] le (j + a) N) :
    Γ ⊢[PRAAx] degreeTerm P Q N M (e' + (a + c)) (j + a) ≐ degreeTerm P' Q' N' M' e' j := by
  refine .orE (eq_or_ne (degreeTerm P' Q' N' M' e' j) qzero) ?_
    (parent_term_of_child P Q N M P' Q' N' M' e' a c j child.wk hj.wk hin.wk Prf.hyp0)
  refine .orE (eq_or_ne (degreeTerm P Q N M (e' + (a + c)) (j + a)) qzero)
    (Prf.hyp0.eqTrans Prf.hyp1.eqSymm) ?_
  exact child_term_of_parent P Q N M P' Q' N' M' e' a c j parent.wk.wk hj.wk.wk hin.wk.wk Prf.hyp0

/-- A child summand whose shifted split is beyond the parent buffer is zero. -/
private theorem child_term_outside (P Q N M P' Q' N' M' e' a c j : PTm n)
    (child : Γ ⊢[PRAAx] childSplits P Q N M P' Q' N' M' e' a c)
    (hj : Γ ⊢[PRAAx] le j N') (hout : Γ ⊢[PRAAx] lt N (j + a)) :
    Γ ⊢[PRAAx] degreeTerm P' Q' N' M' e' j ≐ qzero := by
  refine .orE (eq_or_ne (degreeTerm P' Q' N' M' e' j) qzero) Prf.hyp0 ?_
  have parts := term_live P' Q' N' M' e' j hj.wk Prf.hyp0
  have split := child_splits_at P Q N M P' Q' N' M' e' a c j child.wk (Order.lt_succ_of_le parts.andE₁)
    parts.andE₂.andE₁ parts.andE₂.andE₂
  exact .botE _ (.impE parts.andE₂.andE₁
    (split.andE₁.eqSymm.eqTrans (exponent_outside P N (j + a) hout.wk)))

/-- A parent summand whose split is not the shift of a split inside the child buffer is zero. -/
private theorem parent_term_outside (P Q N M P' Q' N' M' e' a c i : PTm n)
    (parent : Γ ⊢[PRAAx] parentSplits P Q N M P' Q' N' M' e' a c)
    (hi : Γ ⊢[PRAAx] le i N)
    (hout : Γ ⊢[PRAAx] le (succ N') (monus i a + succ N' * monus a i)) :
    Γ ⊢[PRAAx] degreeTerm P Q N M (e' + (a + c)) i ≐ qzero := by
  refine .orE (eq_or_ne (degreeTerm P Q N M (e' + (a + c)) i) qzero) Prf.hyp0 ?_
  have parts := term_live P Q N M (e' + (a + c)) i hi.wk Prf.hyp0
  have split := parent_splits_at P Q N M P' Q' N' M' e' a c i parent.wk (Order.lt_succ_of_le parts.andE₁)
    parts.andE₂.andE₁ parts.andE₂.andE₂
  have inner : neg (degreeTerm P Q N M (e' + (a + c)) i ≐ qzero) :: Γ ⊢[PRAAx] le (monus i a) N' :=
    .orE (lt_or_le N' (monus i a))
      (.botE _ (.impE parts.andE₂.andE₁.wk
        (split.andE₂.andE₂.andE₁.wk.eqTrans (exponent_outside P' N' (monus i a) Prf.hyp0)))) Prf.hyp0
  have position : neg (degreeTerm P Q N M (e' + (a + c)) i ≐ qzero) :: Γ ⊢[PRAAx]
      monus i a + succ N' * monus a i ≐ monus i a :=
    (congrAdd (.eqRefl _) ((congrMul (.eqRefl _) split.andE₁).eqTrans (mul_zero _))).eqTrans (add_zero _)
  exact lt_irrefl _ _ (lt_of_lt_of_le (Order.lt_succ_of_le inner) (le_congr (.eqRefl _) position hout.wk))

/-- The two index maps are inverse to each other on the two index intervals. -/
private theorem positions_cross (N' a i j : PTm n) (hj : Γ ⊢[PRAAx] lt j (succ N')) :
    Γ ⊢[PRAAx] Fm.iff (monus i a + succ N' * monus a i ≐ j) (j + a ≐ i) := by
  refine .andI (.impI ?_) (.impI ?_)
  · refine .orE (lt_or_le i a) ?_ ?_
    · have positive := Common.one_le_monus_of_lt i a
        (Prf.hyp0 : (lt i a) :: (monus i a + succ N' * monus a i ≐ j) :: Γ ⊢[PRAAx] lt i a)
      have large : (lt i a) :: (monus i a + succ N' * monus a i ≐ j) :: Γ ⊢[PRAAx]
          le (succ N') (monus i a + succ N' * monus a i) :=
        le_trans (le_congr (Common.mul_one_right _) (.eqRefl _) (Common.mul_le_mul (le_refl (succ N')) positive))
          (le_add_left _ _)
      exact lt_irrefl _ _ (lt_of_lt_of_le hj.wk.wk (le_congr (.eqRefl _) Prf.hyp1 large))
    · have inside : (le a i) :: (monus i a + succ N' * monus a i ≐ j) :: Γ ⊢[PRAAx] le a i := Prf.hyp0
      have position : (le a i) :: (monus i a + succ N' * monus a i ≐ j) :: Γ ⊢[PRAAx]
          monus i a ≐ j :=
        ((congrAdd (.eqRefl _) ((congrMul (.eqRefl _) inside).eqTrans (mul_zero _))).eqTrans
          (add_zero _)).eqSymm.eqTrans Prf.hyp1
      exact ((congrAdd position.eqSymm (.eqRefl a)).eqTrans (add_comm _ _)).eqTrans (eq_add_of_le inside).eqSymm
  · have image : (j + a ≐ i) :: Γ ⊢[PRAAx] j + a ≐ i := Prf.hyp0
    have inside : (j + a ≐ i) :: Γ ⊢[PRAAx] le a i := le_of_eq_add (image.eqSymm.eqTrans (add_comm _ _))
    have back : (j + a ≐ i) :: Γ ⊢[PRAAx] monus i a ≐ j :=
      (congrMonus image.eqSymm (.eqRefl a)).eqTrans (add_monus j a)
    exact (congrAdd back ((congrMul (.eqRefl _) inside).eqTrans (mul_zero _))).eqTrans (add_zero _)

/-! ## The packed data and the four programs of the reindexing -/

/-- The data of both Cauchy sums, the shift and the child horizon. -/
private def shiftData (P Q N M P' Q' N' M' e e' a : PTm n) : PTm n :=
  pairT (data P Q N M e) (pairT (data P' Q' N' M' e') (pairT a N'))

ipra_subst shiftData [subst_pairT, subst_data]

private def parentBody : PTm 2 :=
  degreeTerm (getP (fstT (var 1))) (getQ (fstT (var 1))) (getN (fstT (var 1))) (getM (fstT (var 1)))
    (getE (fstT (var 1))) (var 0)

private def childBody : PTm 2 :=
  degreeTerm (getP (fstT (sndT (var 1)))) (getQ (fstT (sndT (var 1)))) (getN (fstT (sndT (var 1))))
    (getM (fstT (sndT (var 1)))) (getE (fstT (sndT (var 1)))) (var 0)

private def forwardBody : PTm 2 := var 0 + fstT (sndT (sndT (var 1)))

private def backwardBody : PTm 2 :=
  monus (var 0) (fstT (sndT (sndT (var 1)))) +
    succ (sndT (sndT (sndT (var 1)))) * monus (fstT (sndT (sndT (var 1)))) (var 0)

private theorem parent_body_at (P Q N M P' Q' N' M' e e' a i : PTm n) :
    Γ ⊢[PRAAx] inst2 parentBody i (shiftData P Q N M P' Q' N' M' e e' a) ≐ degreeTerm P Q N M e i := by
  let x := shiftData P Q N M P' Q' N' M' e e' a
  have head : Γ ⊢[PRAAx] fstT x ≐ data P Q N M e := fst_pair _ _
  have body : Γ ⊢[PRAAx] inst2 degreeBody i (fstT x) ≐ inst2 degreeBody i (data P Q N M e) :=
    congrInst2 degreeBody (.eqRefl i) head
  have same : inst2 parentBody i x = inst2 degreeBody i (fstT x) := by
    simp only [parentBody, degreeBody, inst2, subst_degreeTerm, getP, getQ, getN, getM, getE, subst_fstT, subst_sndT,
      Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [same]
  exact body.eqTrans (degree_body_at P Q N M e i)

private theorem child_body_at (P Q N M P' Q' N' M' e e' a i : PTm n) :
    Γ ⊢[PRAAx] inst2 childBody i (shiftData P Q N M P' Q' N' M' e e' a) ≐ degreeTerm P' Q' N' M' e' i := by
  let x := shiftData P Q N M P' Q' N' M' e e' a
  have head : Γ ⊢[PRAAx] fstT (sndT x) ≐ data P' Q' N' M' e' := (snd_pair _ _).fstE
  have body : Γ ⊢[PRAAx] inst2 degreeBody i (fstT (sndT x)) ≐ inst2 degreeBody i (data P' Q' N' M' e') :=
    congrInst2 degreeBody (.eqRefl i) head
  have same : inst2 childBody i x = inst2 degreeBody i (fstT (sndT x)) := by
    simp only [childBody, degreeBody, inst2, subst_degreeTerm, getP, getQ, getN, getM, getE, subst_fstT, subst_sndT,
      Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [same]
  exact body.eqTrans (degree_body_at P' Q' N' M' e' i)

private theorem forward_body_at (P Q N M P' Q' N' M' e e' a j : PTm n) :
    Γ ⊢[PRAAx] inst2 forwardBody j (shiftData P Q N M P' Q' N' M' e e' a) ≐ j + a := by
  have tail := snd_pair (Γ := Γ) (data P Q N M e) (pairT (data P' Q' N' M' e') (pairT a N'))
  simp only [forwardBody, inst2, PTm.subst_add, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  exact congrAdd (.eqRefl j) tail.sndE.fstE

private theorem backward_body_at (P Q N M P' Q' N' M' e e' a i : PTm n) :
    Γ ⊢[PRAAx] inst2 backwardBody i (shiftData P Q N M P' Q' N' M' e e' a) ≐
      monus i a + succ N' * monus a i := by
  have tail := snd_pair (Γ := Γ) (data P Q N M e) (pairT (data P' Q' N' M' e') (pairT a N'))
  simp only [backwardBody, inst2, PTm.subst_add, PTm.subst_mul, PTm.subst_monus, ConciseIPRA.PTm.subst_succ,
    subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact congrAdd (congrMonus (.eqRefl i) tail.sndE.fstE)
    (congrMul (congrSucc tail.sndE.sndE) (congrMonus tail.sndE.fstE (.eqRefl i)))

/-- The column condition of the reindexing at a child index whose image is a parent index. -/
private theorem column_inside (P Q N M P' Q' N' M' e' a c j : PTm n)
    (parent : Γ ⊢[PRAAx] parentSplits P Q N M P' Q' N' M' e' a c)
    (child : Γ ⊢[PRAAx] childSplits P Q N M P' Q' N' M' e' a c)
    (hj : Γ ⊢[PRAAx] lt j (succ N'))
    (hin : Γ ⊢[PRAAx] lt (inst2 forwardBody j (shiftData P Q N M P' Q' N' M' (e' + (a + c)) e' a)) (succ N)) :
    Γ ⊢[PRAAx] recode (inst2 parentBody (inst2 forwardBody j (shiftData P Q N M P' Q' N' M' (e' + (a + c)) e' a))
        (shiftData P Q N M P' Q' N' M' (e' + (a + c)) e' a)) ≐
      recode (inst2 childBody j (shiftData P Q N M P' Q' N' M' (e' + (a + c)) e' a)) := by
  have image := forward_body_at (Γ := Γ) P Q N M P' Q' N' M' (e' + (a + c)) e' a j
  have inside := Order.le_of_lt_succ (lt_congr image (.eqRefl _) hin)
  exact recode_congr ((congrInst2 parentBody image (.eqRefl _)).eqTrans
    ((parent_body_at P Q N M P' Q' N' M' (e' + (a + c)) e' a (j + a)).eqTrans
      ((terms_agree P Q N M P' Q' N' M' e' a c j parent child (Order.le_of_lt_succ hj) inside).eqTrans
        (child_body_at P Q N M P' Q' N' M' (e' + (a + c)) e' a j).eqSymm)))

/-- The column condition of the reindexing at a child index whose image is beyond the parent
buffer. -/
private theorem column_outside (P Q N M P' Q' N' M' e' a c j : PTm n)
    (child : Γ ⊢[PRAAx] childSplits P Q N M P' Q' N' M' e' a c)
    (hj : Γ ⊢[PRAAx] lt j (succ N'))
    (hout : Γ ⊢[PRAAx] le (succ N) (inst2 forwardBody j (shiftData P Q N M P' Q' N' M' (e' + (a + c)) e' a))) :
    Γ ⊢[PRAAx] recode (inst2 childBody j (shiftData P Q N M P' Q' N' M' (e' + (a + c)) e' a)) ≐ qzero := by
  have image := forward_body_at (Γ := Γ) P Q N M P' Q' N' M' (e' + (a + c)) e' a j
  have outside : Γ ⊢[PRAAx] lt N (j + a) := le_congr (.eqRefl _) image hout
  exact (recode_congr ((child_body_at P Q N M P' Q' N' M' (e' + (a + c)) e' a j).eqTrans
    (child_term_outside P Q N M P' Q' N' M' e' a c j child (Order.le_of_lt_succ hj) outside))).eqTrans
    (recode_eq _ qzero_canonical)

/-! ## The comparison -/

/-- If the splits of the parent degree `e' + (a + c)` and of the child degree `e'` with nonzero
factor coefficients correspond under the shift by `(a, c)` with equal coefficients, the two Cauchy
sums are the same code. -/
theorem convolution_shift (P Q N M P' Q' N' M' e' a c : PTm n)
    (parent : Γ ⊢[PRAAx] parentSplits P Q N M P' Q' N' M' e' a c)
    (child : Γ ⊢[PRAAx] childSplits P Q N M P' Q' N' M' e' a c) :
    Γ ⊢[PRAAx] degreeConvolution P Q N M (e' + (a + c)) ≐ degreeConvolution P' Q' N' M' e' := by
  let e := e' + (a + c)
  let x := shiftData P Q N M P' Q' N' M' e e' a
  have cross : Γ ⊢[PRAAx] crossed backwardBody forwardBody (succ N) (succ N') x := by
    unfold crossed inverseFrom
    ipra_enter [hi, hj] using [x, e, subst_shiftData, ConciseIPRA.PTm.subst_succ, PTm.subst_add]
    exact .andI
      (.impI ((forward_body_at _ _ _ _ _ _ _ _ _ _ _ (var 0)).eqTrans
        ((positions_cross _ _ (var 1) (var 0) hj.wk).andE₁.impE
          ((backward_body_at _ _ _ _ _ _ _ _ _ _ _ (var 1)).eqSymm.eqTrans Prf.hyp0))))
      (.impI ((backward_body_at _ _ _ _ _ _ _ _ _ _ _ (var 1)).eqTrans
        ((positions_cross _ _ (var 1) (var 0) hj.wk).andE₂.impE
          ((forward_body_at _ _ _ _ _ _ _ _ _ _ _ (var 0)).eqSymm.eqTrans Prf.hyp0))))
  have rows : Γ ⊢[PRAAx] rowSupport parentBody backwardBody (succ N) (succ N') x := by
    unfold rowSupport
    ipra_enter [hi, hout] with [parent] using [x, e, subst_shiftData, subst_parentSplits,
      ConciseIPRA.PTm.subst_succ, PTm.subst_add]
    exact (recode_congr ((parent_body_at _ _ _ _ _ _ _ _ _ _ _ (var 0)).eqTrans
      (parent_term_outside _ _ _ _ _ _ _ _ _ _ _ (var 0) parent (Order.le_of_lt_succ hi)
        (le_congr (.eqRefl _) (backward_body_at _ _ _ _ _ _ _ _ _ _ _ (var 0)) hout)))).eqTrans
      (recode_eq _ qzero_canonical)
  have cols : Γ ⊢[PRAAx] columnSupport parentBody childBody forwardBody (succ N) (succ N') x := by
    unfold columnSupport
    ipra_enter [hj] with [parent, child] using [x, e, subst_shiftData, subst_parentSplits, subst_childSplits,
      ConciseIPRA.PTm.subst_succ, PTm.subst_add]
    exact .andI (.impI (column_inside _ _ _ _ _ _ _ _ _ _ _ (var 0) parent.wk child.wk hj.wk Prf.hyp0))
      (.impI (column_outside _ _ _ _ _ _ _ _ _ _ _ (var 0) child.wk hj.wk Prf.hyp0))
  have total := partial_reindex_sum parentBody childBody backwardBody forwardBody (succ N) (succ N') x
    cross rows cols
  have left : Γ ⊢[PRAAx] degreeConvolution P Q N M e ≐ GaussianRationalFiniteSum.sum parentBody (succ N) x := by
    refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
    unfold GaussianRationalFiniteSum.termsEqual
    ipra_enter [hi] using [x, e, subst_shiftData, subst_data, ConciseIPRA.PTm.subst_succ, PTm.subst_add]
    exact (degree_body_at _ _ _ _ _ (var 0)).eqTrans (parent_body_at _ _ _ _ _ _ _ _ _ _ _ (var 0)).eqSymm
  have right : Γ ⊢[PRAAx] degreeConvolution P' Q' N' M' e' ≐ GaussianRationalFiniteSum.sum childBody (succ N') x := by
    refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
    unfold GaussianRationalFiniteSum.termsEqual
    ipra_enter [hi] using [x, e, subst_shiftData, subst_data, ConciseIPRA.PTm.subst_succ, PTm.subst_add]
    exact (degree_body_at _ _ _ _ _ (var 0)).eqTrans (child_body_at _ _ _ _ _ _ _ _ _ _ _ (var 0)).eqSymm
  exact left.eqTrans (total.eqTrans right.eqSymm)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceCoefficientReductionPivotConvolution
