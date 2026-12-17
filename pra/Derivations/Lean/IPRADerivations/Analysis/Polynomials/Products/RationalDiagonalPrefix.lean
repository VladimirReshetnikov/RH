import IPRADerivations.Analysis.Polynomials.Products.RationalDiagonalTail
import IPRADerivations.Analysis.Polynomials.Products.RationalFrameQuotient
import IPRADerivations.Analysis.Polynomials.Products.RationalWeightedCompression

/-! # Local weights on selected columns under a diagonal change

The bounds may cover only a prefix of the rectangular table, or
any interval inside it. A diagonal change multiplies each selected
column by a single polynomial. The other columns are unrestricted.
Both this operation and monic reduction keep the full table width. -/

set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 8700

namespace LeanProofs.IPRA.Analysis

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalMatrixFiniteSums (scalar_dot_single)
open GaussianRationalRightMapRank (right_map_cell)
open GaussianRationalSyntheticDivision (qmul_congr qmul_zero_right)
open RationalAlgebra (multiply_commutative)
open RationalArithmetic (multiply subst_multiply)
open RationalDivision (divide)
open RationalGaussianEmbedding (scalarOne)
open RationalIntegralColumns (weightedTail weightedRow weighted_at subst_weightedTail)
open RationalPolynomialDot (value subst_value)
open RationalPolynomialMatrix (product product_value subst_product sample_at subst_sample)
open RationalPrimeValuation (nonzero)
open RationalWeightedLocal (coefficients subst_coefficients weighted)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {p a b w P Q X F m d e r h k l i j : PTm n}

theorem RationalScalarRows.weighted_compressed_interval (d : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (hf : Γ ⊢[PRAAx] RationalIntegralBuffers.coefficients p F m)
    (hk : Γ ⊢[PRAAx] le k l) (src : Γ ⊢[PRAAx] weightedTail p b P h r k e) :
    Γ ⊢[PRAAx] weightedTail p b (compressedTable F m P h l e d) h r k d := by
  unfold weightedTail weightedRow
  ipra_enter [hi,hj,hr] with [hp,hm,hf,hk,src] using [subst_prime,
    RationalIntegralBuffers.subst_coefficients,subst_weightedTail,subst_compressedTable,
    subst_cell,subst_coefficients]
  ipra_rw [compressed_at _ _ _ _ _ _ _ _ _ hi (lt_of_lt_of_le hj hk)] using [subst_coefficients]
  exact weighted_compress _ hp hm hf (weighted_at src hi hj hr)

theorem RationalWeightedConvolution.coefficient_product (hp : Γ ⊢[PRAAx] prime p)
    (left : Γ ⊢[PRAAx] coefficients p a P (succ d))
    (right : Γ ⊢[PRAAx] coefficients p b Q (succ e)) :
    Γ ⊢[PRAAx] coefficients p (multiply a b)
      (RationalPolynomialProductGaussianEmbedding.product P Q d e) (succ (d+e)) := by
  unfold coefficients
  ipra_enter [hu] with [hp,left,right] using [subst_prime,subst_coefficients,subst_multiply,
    RationalPolynomialProductGaussianEmbedding.subst_product]
  exact convolution _ _ _ _ _ _ _ _ hp left right (Common.le_of_lt_succ hu)

namespace RationalPolynomialDiagonal

open private off_value from IPRADerivations.Analysis.Polynomials.Products.RationalDiagonalTail

theorem product_diagonal (P X d t z : PTm n)
    (hi : Γ ⊢[PRAAx] lt i h) (hj : Γ ⊢[PRAAx] lt j l) :
    Γ ⊢[PRAAx] value (cell (product P (diagonal X d t l) d h l l) i j) (d+d) z ≐
      value (RationalPolynomialProductGaussianEmbedding.product
        (cell P i j) (cell (diagonal X d t l) j j) d d) (d+d) z := by
  refine (product_value _ _ _ _ _ hi hj).eqTrans ((right_map_cell _ _ _ _ _ _ _ hi hj).eqTrans
    ((scalar_dot_single _ _ _ _ _ _ hj ?_).eqTrans ?_))
  · ipra_enter [hu,ne] with [hj] using [subst_sample,subst_diagonal]
    exact (qmul_congr (.eqRefl _) (off_value _ _ _ _ hu hj ne)).eqTrans (qmul_zero_right _)
  · exact (qmul_congr (sample_at _ _ _ hi hj) (sample_at _ _ _ hj hj)).eqTrans
      (RationalPolynomialDot.mul _ _ _ _ _).eqSymm

theorem weighted_product_interval (t : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hk : Γ ⊢[PRAAx] le k l) (src : Γ ⊢[PRAAx] weightedTail p a P h r k d)
    (unit : Γ ⊢[PRAAx] weighted p b scalarOne) (hx : Γ ⊢[PRAAx] coefficients p b X (succ d)) :
    Γ ⊢[PRAAx] weightedTail p (multiply a b) (product P (diagonal X d t l) d h l l) h r k (d+d) := by
  have bound := weighted_columns t l hp unit hx
  unfold weightedTail weightedRow
  ipra_enter [hi,hj,hr] with [hp,hk,src,bound] using [subst_prime,subst_weightedTail,subst_cell,
    subst_coefficients,subst_product,subst_diagonal,subst_multiply]
  have hjl := lt_of_lt_of_le hj hk
  refine RationalWeightedLocal.of_values ?_ (RationalWeightedConvolution.coefficient_product
    hp (weighted_at src hi hj hr) (weighted_at bound hjl hjl (zero_le _)))
  ipra_enter with [hi,hjl] using [subst_value,subst_cell,subst_product,subst_diagonal,
    RationalPolynomialProductGaussianEmbedding.subst_product]
  exact product_diagonal _ _ _ _ _ hi hjl

theorem weighted_product_quotient (t : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hk : Γ ⊢[PRAAx] le k l) (hn : Γ ⊢[PRAAx] nonzero w)
    (unit : Γ ⊢[PRAAx] weighted p w scalarOne) (hx : Γ ⊢[PRAAx] coefficients p w X (succ d))
    (src : Γ ⊢[PRAAx] weightedTail p (divide b w) P h r k d) :
    Γ ⊢[PRAAx] weightedTail p b (product P (diagonal X d t l) d h l l) h r k (d+d) := by
  refine RationalIntegralColumns.cancel_factor hn ?_
  ipra_rw [multiply_commutative w (divide b w)] using [subst_weightedTail]
  exact weighted_product_interval t hp hk src unit hx

#print axioms RationalScalarRows.weighted_compressed_interval
#print axioms product_diagonal
#print axioms weighted_product_quotient

end RationalPolynomialDiagonal

end LeanProofs.IPRA.Analysis
