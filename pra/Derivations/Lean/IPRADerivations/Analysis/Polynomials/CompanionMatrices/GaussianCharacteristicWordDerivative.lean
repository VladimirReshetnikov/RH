import IPRADerivations.Analysis.Polynomials.CompanionMatrices.GaussianCharacteristicVariation
import IPRADerivations.Analysis.Polynomials.Products.GaussianRationalPolynomialProductDerivative

/-! # Differentiating a word of the characteristic determinant

The sum over replaced columns grows with the word prefix. At a successor
the old replacements pick up the new factor and the last replacement picks
up the diagonal indicator. This is the product rule inside iPRA. -/

set_option autoImplicit false
set_option maxHeartbeats 980000
set_option maxRecDepth 19000

namespace LeanProofs.IPRA.Analysis.GaussianCharacteristicVariation

open_ipra
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit digit_bound)
open GaussianColumnLinearity (insertColumn subst_insertColumn selected unchanged wordPrefix
  subst_wordPrefix prefix_before prefix_step)
open GaussianPolynomialDeterminantTerms (cell stage stage_succ stage_zero stage_length subst_stage
  factor_length term signPoint)
open GaussianRationalCharacteristicPolynomial (characteristicTable subst_characteristicTable
  shiftedTable subst_shiftedTable shifted_lookup cellPolynomial cell_evaluation cell_head
  cell_length table_lookup_at table_shape)
open GaussianRationalFiberVandermonde (delta delta_canonical)
open GaussianRationalFiniteProduct (product_zero)
open GaussianRationalFiniteSum (sum sum_zero sum_succ)
open GaussianRationalHorner (evaluate subst_evaluate qmul qadd qzero horner_zero)
open GaussianRationalHornerDerivative (prefixF prefix_zero prefix_succ evaluate_constant)
open GaussianRationalMonicReduction (evaluate_congr singleton_length singleton_evaluation)
open GaussianRationalSyntheticDivision (qmul_congr qadd_congr qzero_add qzero_canonical
  qone_canonical qmul_zero_left first_prefix)
open GaussianScalarIdentityDeterminant (identityTable subst_identityTable identity_lookup)

local notation "derivative" => GaussianRationalHornerDerivative.evaluate

variable {n : ℕ} {Γ : List (Fm PTm n)} {m j : PTm n}

def wordData (Z m w j : PTm n) := pairT Z (pairT m (pairT w j))
def wordBody : PTm 2 :=
  let d := sndT (var 1)
  wordPrefix (insertColumn (fstT (var 1)) (identityTable (fstT d)) (fstT d) (var 0))
    (fstT d) (fstT (sndT d)) (sndT (sndT d))
def wordSum (Z m w j : PTm n) := sum wordBody j (wordData Z m w j)

ipra_subst wordData
ipra_subst wordSum

theorem word_body_at (Z m w j s : PTm n) : Γ ⊢[PRAAx]
    inst2 wordBody s (wordData Z m w j) ≐ wordPrefix (insertColumn Z (identityTable m) m s) m w j := by
  ipra_eval [wordBody,wordData]

private theorem earlier (Z w : PTm n) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] sum wordBody j (wordData Z m w (succ j)) ≐
      qmul (wordSum Z m w j) (cell Z (digit m w j) j) := by
  ipra_qsum_congr [hs] with [hj] using [wordSum,subst_wordData,
    GaussianPolynomialDeterminantTerms.subst_cell,Foundations.RuntimePermutationWords.subst_digit]
  ipra_scope s sh Δ shifting [Z,m,w,j]
  refine (word_body_at _ _ _ _ _).eqTrans ((prefix_step _ _ _ _).eqTrans
    (qmul_congr (word_body_at _ _ _ _ _).eqSymm (unchanged Z' (identityTable m')
      (digit_bound _ _ _ hj) hj ?_)))
  exact .impI ((Common.ne_of_lt hs).wk.impE Prf.hyp0.eqSymm)

theorem word_step (Z w : PTm n) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] wordSum Z m w (succ j) ≐
      qadd (qmul (wordSum Z m w j) (cell Z (digit m w j) j))
        (qmul (wordPrefix Z m w j) (cell (identityTable m) (digit m w j) j)) := by
  refine (GaussianRationalFiniteSum.sum_succ _ _ _).eqTrans (qadd_congr (earlier Z w hj) ?_)
  exact (word_body_at _ _ _ _ _).eqTrans ((prefix_step _ _ _ _).eqTrans
    (qmul_congr (prefix_before Z _ w (le_trans (le_succ_self _) hj))
      (selected Z _ (digit_bound _ _ _ hj) hj)))

theorem derivative_congr {P Q : PTm n} (z : PTm n) (h : Γ ⊢[PRAAx] P ≐ Q) :
    Γ ⊢[PRAAx] derivative P z ≐ derivative Q z :=
  congrAp3 prefixF (congrFst h) h (.eqRefl z)

theorem cell_derivative (A i j z : PTm n) : Γ ⊢[PRAAx]
    derivative (cellPolynomial A i j) z ≐ delta i j := by
  let C := cellPolynomial A i j
  have d := (prefix_succ (Γ := Γ) C z zero).eqTrans
    ((qadd_congr ((qmul_congr (prefix_zero _ _) (.eqRefl z)).eqTrans (qmul_zero_left z))
      (horner_zero C z)).eqTrans (qzero_add _ qzero_canonical))
  have v := (first_prefix (Γ := Γ) C z).eqTrans ((qadd_congr (.eqRefl _) (cell_head A i j)).eqTrans
    (qzero_add _ (delta_canonical _ _)))
  exact (congrAp3 prefixF (cell_length A i j) (.eqRefl C) (.eqRefl z)).eqTrans
    ((prefix_succ C z one).eqTrans ((qadd_congr
      ((qmul_congr d (.eqRefl z)).eqTrans (qmul_zero_left z)) v).eqTrans
        (qzero_add _ (delta_canonical _ _))))

theorem word_derivative (A w z : PTm n) (hj : Γ ⊢[PRAAx] le j m) :
    let C := stage (characteristicTable A m) m one w j
    let Z := shiftedTable A m z
    Γ ⊢[PRAAx] evaluate C z ≐ wordPrefix Z m w j ⋏ derivative C z ≐ wordSum Z m w j := by
  dsimp only
  ipra_induct_upto j (⟨trivial,trivial⟩) using [subst_stage,subst_characteristicTable,
    subst_shiftedTable,subst_evaluate,GaussianRationalHornerDerivative.subst_evaluate,
    subst_wordPrefix,subst_wordSum]
  · have h := stage_zero (Γ := Γ) (characteristicTable A m) m one w
    exact .andI ((evaluate_congr h (.eqRefl z)).eqTrans ((singleton_evaluation _ _).eqTrans
      ((GaussianTranslatedNonconstant.recode_eq _ qone_canonical).eqTrans (product_zero _ _).eqSymm)))
      ((evaluate_constant _ _ ((congrFst h).eqTrans (singleton_length _))).eqTrans (GaussianRationalFiniteSum.sum_zero _ _).eqSymm)
  · ipra_step [ih,hi] with [hj] using [subst_stage,subst_characteristicTable,subst_shiftedTable,
      subst_evaluate,GaussianRationalHornerDerivative.subst_evaluate,subst_wordPrefix,subst_wordSum]
    ipra_scope i sh Δ shifting [A,m,w,z]
    have hi' := le_trans hi hj
    have hiw := digit_bound _ w' _ hi'
    have step := stage_succ (Γ := Δ) (characteristicTable A' m') m' one w' i
    have hP := stage_length (Γ := Δ) (characteristicTable A' m') m' one w' i
    have hQ := factor_length _ _ _ w' _ (table_shape A' m') hi'
    have t := table_lookup_at A' _ _ _ hiw hi'
    have v := (evaluate_congr t (.eqRefl z')).eqTrans ((cell_evaluation _ _ _ _).eqTrans
      (shifted_lookup A' _ z' _ _ hiw hi').eqSymm)
    have d := (derivative_congr z' t).eqTrans ((cell_derivative _ _ _ _).eqTrans
      (identity_lookup _ _ _ hiw hi').eqSymm)
    refine .andI ((evaluate_congr step (.eqRefl z')).eqTrans
      ((GaussianRationalPolynomialProduct.product_evaluation _ _ _ _ _ hP hQ).eqTrans
        ((qmul_congr ih.andE₁ v).eqTrans (prefix_step _ _ _ _).eqSymm))) ?_
    exact (derivative_congr z' step).eqTrans
      ((GaussianRationalPolynomialProductDerivative.product_derivative _ _ _ _ _ hP hQ).eqTrans
        ((qadd_congr (qmul_congr ih.andE₂ v) (qmul_congr ih.andE₁ d)).eqTrans
          (word_step _ _ hi').eqSymm))

theorem term_derivative (A m w z : PTm n) : Γ ⊢[PRAAx]
    derivative (term (characteristicTable A m) m one w) z ≐
      qmul (signPoint m w) (wordSum (shiftedTable A m z) m w m) :=
  (GaussianRationalLinearDerivative.scaled_derivative _ _ _).eqTrans
    (qmul_congr (.eqRefl _) (word_derivative A w z (le_refl m)).andE₂)

#print axioms word_step
#print axioms cell_derivative
#print axioms word_derivative
#print axioms term_derivative

end LeanProofs.IPRA.Analysis.GaussianCharacteristicVariation
