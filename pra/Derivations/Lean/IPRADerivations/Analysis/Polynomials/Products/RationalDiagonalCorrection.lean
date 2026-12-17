import IPRADerivations.Analysis.Polynomials.Products.RationalPolynomialCorrection
import IPRADerivations.Analysis.Polynomials.Products.RationalDiagonalPrefix

/-! # Diagonal corrections before an integral change of basis

The cost of the diagonal falls on the first t original columns.
For the other columns the only required bound is on the sum
already formed by the right change of basis. -/

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 9400

namespace LeanProofs.IPRA.Analysis.RationalPolynomialDiagonal

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr)
open RationalDivision (divide)
open RationalGaussianEmbedding (scalarOne)
open RationalGraphColumns (changeTable value_zero value_succ subst_changeTable
  correction correction_weight correction_absent subst_correction weighted_correction)
open RationalIntegralColumns (weightedTail weightedRow weighted_at subst_weightedTail)
open RationalMatrixAlgebra (integralRect)
open RationalPolynomialDot (value subst_value)
open RationalPolynomialMatrix (product subst_product)
open RationalPolynomialPadding (widen widened subst_widen)
open RationalPrimeValuation (nonzero)
open RationalWeightedLocal (weighted coefficients subst_coefficients)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {p q w A B X d t h k l r i j : PTm n}

theorem unchanged_value (A B X d z : PTm n) (hk : Γ ⊢[PRAAx] le k l)
    (hi : Γ ⊢[PRAAx] lt i h) (hj : Γ ⊢[PRAAx] lt j r) :
    Γ ⊢[PRAAx] value (cell (changeTable (product A (diagonal X d zero l) d h l l)
      B h k r (d+d)) i j) (d+d) z ≐ value (cell (changeTable A B h k r d) i j) d z := by
  ipra_induct_upto k
  · exact (value_zero _ _ _ _ hi hj).eqTrans (value_zero _ _ _ _ hi hj).eqSymm
  · ipra_step [ih,hs] with [hi,hj,hk]
    exact (value_succ _ _ _ _ _ hi hj).eqTrans ((qadd_congr ih
      (qmul_congr (product_suffix _ _ _ _ hi (le_trans hs hk) (zero_le _)) (.eqRefl _))).eqTrans
        (value_succ _ _ _ _ _ hi hj).eqSymm)

theorem unchanged_weight (X : PTm n) (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le k l)
    (src : Γ ⊢[PRAAx] weightedTail p q (changeTable A B h k r d) h zero r d) :
    Γ ⊢[PRAAx] weightedTail p q (changeTable (product A (diagonal X d zero l) d h l l)
      B h k r (d+d)) h zero r (d+d) := by
  unfold weightedTail weightedRow
  ipra_enter [hi,hj,low] with [hp,hk,src] using [subst_prime,subst_weightedTail,subst_cell,
    subst_coefficients,subst_changeTable,subst_product,subst_diagonal]
  refine RationalWeightedLocal.of_values (Q := widen _ _) ?_
    (RationalWeightedConvolution.weighted_pad _ hp (weighted_at src hi hj low))
  ipra_enter with [hi,hj,hk] using [subst_value,subst_cell,subst_changeTable,subst_product,subst_diagonal,subst_widen]
  exact (unchanged_value _ _ _ _ _ hk hi hj).eqTrans (widened _ _ _).eqSymm

theorem correction_bound (hp : Γ ⊢[PRAAx] prime p)
    (ht : Γ ⊢[PRAAx] le t k) (hk : Γ ⊢[PRAAx] le k l)
    (hn : Γ ⊢[PRAAx] nonzero w) (unit : Γ ⊢[PRAAx] weighted p w scalarOne)
    (hx : Γ ⊢[PRAAx] coefficients p w X (succ d))
    (cols : Γ ⊢[PRAAx] weightedTail p (divide q w) A h zero t d) :
    Γ ⊢[PRAAx] weightedTail p q (correction
      (product A (diagonal X d t l) d h l l) (product A (diagonal X d zero l) d h l l)
      h k (d+d)) h zero k (d+d) := by
  have changed := weighted_product_quotient t hp (le_trans ht hk) hn unit hx cols
  have original := weighted_product_quotient zero hp (le_trans ht hk) hn unit hx cols
  unfold weightedTail weightedRow
  ipra_enter [hi,hj,low] with [hp,hk,changed,original] using [subst_prime,subst_weightedTail,
    subst_cell,subst_coefficients,subst_correction,subst_product,subst_diagonal]
  ipra_scope [i,j] sh Δ shifting [t]
  ipra_cases (lt_or_le j t') as [early,late] with [hp,hk,changed,original,hi,hj,low]
  · exact correction_weight hp hi hj (weighted_at changed hi early low) (weighted_at original hi early low)
  · refine correction_absent _ hp hi hj ?_
    ipra_enter with [hi,hj,hk,late] using [subst_value,subst_cell,subst_product,subst_diagonal]
    have hl := lt_of_lt_of_le hj hk
    exact (product_suffix _ _ _ _ hi hl late).eqTrans (product_suffix _ _ _ _ hi hl (zero_le _)).eqSymm

theorem weighted_diagonal_change (hp : Γ ⊢[PRAAx] prime p)
    (ht : Γ ⊢[PRAAx] le t k) (hk : Γ ⊢[PRAAx] le k l) (hb : Γ ⊢[PRAAx] integralRect p B k r)
    (src : Γ ⊢[PRAAx] weightedTail p q (changeTable A B h k r d) h zero r d)
    (hn : Γ ⊢[PRAAx] nonzero w) (unit : Γ ⊢[PRAAx] weighted p w scalarOne)
    (hx : Γ ⊢[PRAAx] coefficients p w X (succ d))
    (cols : Γ ⊢[PRAAx] weightedTail p (divide q w) A h zero t d) :
    Γ ⊢[PRAAx] weightedTail p q (changeTable (product A (diagonal X d t l) d h l l)
      B h k r (d+d)) h zero r (d+d) :=
  weighted_correction hp hb (unchanged_weight X hp hk src) (correction_bound hp ht hk hn unit hx cols)

theorem weighted_first_change (hp : Γ ⊢[PRAAx] prime p)
    (h1 : Γ ⊢[PRAAx] le one k) (hk : Γ ⊢[PRAAx] le k l) (hb : Γ ⊢[PRAAx] integralRect p B k k)
    (src : Γ ⊢[PRAAx] weightedTail p q (changeTable A B h k k d) h zero k d)
    (hn : Γ ⊢[PRAAx] nonzero w) (unit : Γ ⊢[PRAAx] weighted p w scalarOne)
    (hx : Γ ⊢[PRAAx] coefficients p w X (succ d))
    (first : Γ ⊢[PRAAx] weightedTail p (divide q w) A h zero one d) :
    Γ ⊢[PRAAx] weightedTail p q (changeTable (product A (diagonal X d one l) d h l l)
      B h k k (d+d)) h zero k (d+d) :=
  weighted_diagonal_change hp h1 hk hb src hn unit hx first

#print axioms correction_bound
#print axioms weighted_diagonal_change
#print axioms weighted_first_change

end LeanProofs.IPRA.Analysis.RationalPolynomialDiagonal
