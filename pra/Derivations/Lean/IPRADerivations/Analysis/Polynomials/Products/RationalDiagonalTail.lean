import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianScalarDotSupport
import IPRADerivations.Analysis.Polynomials.Determinants.RationalEmbedding.RationalGraphResponse
import IPRADerivations.Analysis.Polynomials.Determinants.RationalEmbedding.RationalPolynomialDiagonal
import IPRADerivations.Analysis.Polynomials.Products.RationalIntegralConstant
import IPRADerivations.Analysis.Polynomials.Products.RationalPolynomialPadding
import IPRADerivations.Analysis.Polynomials.Products.RationalProductEvaluation
import IPRADerivations.Analysis.Polynomials.Products.RationalWeightedColumns

/-! # Right diagonal changes preserve the untouched polynomial columns

Only the first t diagonal entries are changed. Every later column
of the product represents the original polynomial at twice its
declared degree bound. Its local weight therefore requires no
estimate for the changed entries or for the earlier columns. -/

set_option autoImplicit false
set_option maxHeartbeats 520000
set_option maxRecDepth 8700

namespace LeanProofs.IPRA.Analysis

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Foundations.BoundedFormulas (sg_of_zero)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalHorner (qzero horner_canonical)
open GaussianRationalMatrixFiniteSums (scalar_dot_single)
open GaussianRationalRightMapRank (right_map_cell)
open GaussianRationalSyntheticDivision (qmul_congr qmul_zero_right)
open GaussianReciprocalHorner (qmul_one_right)
open RationalArithmetic (select_one select_zero)
open RationalConstantMatrix (buffer_evaluation)
open RationalDivision (multiply_rationalEq_congr rationalEq_refl)
open RationalGaussianEmbedding (embed_one)
open RationalGraphColumns (coefficient_of_values)
open RationalIntegralColumns (weightedTail weightedRow weighted_at subst_weightedTail)
open RationalPolynomialDot (value subst_value)
open RationalPolynomialMatrix (product product_value subst_product sample sample_at subst_sample)
open RationalPolynomialPadding (widen widened subst_widen)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p b P Q d : PTm n}

namespace RationalWeightedLocal

theorem of_values (eq : Γ ⊢[PRAAx] Fm.all (value (Syn.shift P) (Syn.shift d) (var 0) ≐
      value (Syn.shift Q) (Syn.shift d) (var 0)))
    (src : Γ ⊢[PRAAx] coefficients p b Q (succ d)) :
    Γ ⊢[PRAAx] coefficients p b P (succ d) := by
  unfold coefficients
  ipra_enter [hu] with [eq,src] using [subst_value,subst_coefficients,RationalMatrixAlgebra.subst_up_shift]
  refine RationalIntegralBuffers.transfer _ (multiply_rationalEq_congr (rationalEq_refl _)
    (coefficient_of_values _ _ _ _ hu ?_)) (get _ _ _ _ _ src hu)
  simpa only [Syn.shift,Syn.subst_subst,Syn.subst_var,Syn.up_succ] using eq

end RationalWeightedLocal

namespace RationalPolynomialDiagonal

variable {h l i j k t : PTm n}

private theorem off_value (X d t z : PTm n) (hi : Γ ⊢[PRAAx] lt i l) (hj : Γ ⊢[PRAAx] lt j l)
    (ne : Γ ⊢[PRAAx] neg (i ≐ j)) :
    Γ ⊢[PRAAx] cell (sample (diagonal X d t l) d l l z) i j ≐ qzero := by
  have e := lookup X d t l i j hi hj
  unfold coordinate at e
  exact (sample_at _ _ _ hi hj).eqTrans ((RationalPolynomialDot.congr
    (e.eqTrans (select_zero _ _ _ (eqb_of_ne ne)))).eqTrans (RationalPolynomialDot.empty _ _))

theorem product_suffix (P X d z : PTm n) (hi : Γ ⊢[PRAAx] lt i h) (hj : Γ ⊢[PRAAx] lt j l)
    (ht : Γ ⊢[PRAAx] le t j) :
    Γ ⊢[PRAAx] value (cell (product P (diagonal X d t l) d h l l) i j) (d+d) z ≐
      value (cell P i j) d z := by
  refine (product_value _ _ _ _ _ hi hj).eqTrans ((right_map_cell _ _ _ _ _ _ _ hi hj).eqTrans
    ((scalar_dot_single _ _ _ _ _ _ hj ?_).eqTrans ?_))
  · ipra_enter [hu,ne] with [hj] using [subst_sample,subst_diagonal]
    exact (qmul_congr (.eqRefl _) (off_value _ _ _ _ hu hj ne)).eqTrans (qmul_zero_right _)
  · have e := lookup X d t l j j hj hj
    unfold coordinate at e
    have unit := (e.eqTrans (select_one _ _ _ (eqb_of_eq (.eqRefl _)))).eqTrans
      (select_zero _ _ _ (sg_of_zero ht))
    refine (qmul_congr (sample_at _ _ _ hi hj) ?_).eqTrans (qmul_one_right _ (horner_canonical _ _ _))
    exact (sample_at _ _ _ hj hj).eqTrans ((RationalPolynomialDot.congr unit).eqTrans
      ((buffer_evaluation _ _ _).eqTrans embed_one))

theorem weighted_product_tail (X : PTm n) (hp : Γ ⊢[PRAAx] prime p) (ht : Γ ⊢[PRAAx] le t k)
    (src : Γ ⊢[PRAAx] weightedTail p b P h k l d) :
    Γ ⊢[PRAAx] weightedTail p b (product P (diagonal X d t l) d h l l) h k l (d+d) := by
  unfold weightedTail weightedRow
  ipra_enter [hi,hj,hk] with [hp,ht,src] using [subst_prime,subst_weightedTail,subst_cell,
    RationalWeightedLocal.subst_coefficients,subst_product,subst_diagonal]
  refine RationalWeightedLocal.of_values (Q := widen _ _) ?_
    (RationalWeightedConvolution.weighted_pad _ hp (weighted_at src hi hj hk))
  ipra_enter with [hi,hj,hk,ht] using [subst_value,subst_cell,subst_product,subst_diagonal,subst_widen]
  exact (product_suffix _ _ _ _ hi hj (le_trans ht hk)).eqTrans (widened _ _ _).eqSymm

#print axioms product_suffix
#print axioms weighted_product_tail

end RationalPolynomialDiagonal

end LeanProofs.IPRA.Analysis
