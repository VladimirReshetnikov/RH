import IPRADerivations.Analysis.Polynomials.Products.RationalDiagonalPrefix

/-! # Changing a block of columns scaled by one polynomial

A common polynomial factor on the first k columns survives an
arbitrary rational change of those columns. The local estimate uses
only the changed columns. The polynomial factor need not be integral
and the rational change need not be square or integral. -/

set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 9000

namespace LeanProofs.IPRA.Analysis.RationalPolynomialDiagonal

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Totatives (sg_lt)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalCoefficientScaling (qmul_add)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr qmul_zero_right)
open GaussianReciprocalHorner (qmul_associative)
open RationalArithmetic (multiply select_one subst_multiply)
open RationalDivision (divide)
open RationalGraphColumns (changeTable subst_changeTable value_zero value_succ)
open RationalIntegralColumns (weightedTail weightedRow weighted_at subst_weightedTail)
open RationalPolynomialDot (value subst_value)
open RationalPolynomialMatrix (product subst_product)
open RationalPrimeValuation (nonzero)
open RationalWeightedLocal (coefficients subst_coefficients)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {p a b w P X B d h k l r t i j : PTm n}

theorem product_prefix (P X d z : PTm n) (hi : Γ ⊢[PRAAx] lt i h)
    (hj : Γ ⊢[PRAAx] lt j k) (hk : Γ ⊢[PRAAx] le k l) :
    Γ ⊢[PRAAx] value (cell (product P (diagonal X d k l) d h l l) i j) (d+d) z ≐
      qmul (value X d z) (value (cell P i j) d z) := by
  have hl := lt_of_lt_of_le hj hk
  have e := lookup X d k l j j hl hl
  unfold coordinate at e
  have f := (e.eqTrans (select_one _ _ _ (eqb_of_eq (.eqRefl _)))).eqTrans
    (select_one _ _ _ (sg_lt hj))
  exact (product_diagonal P X d k z hi hl).eqTrans ((RationalPolynomialDot.mul _ _ _ _ _).eqTrans
    ((qmul_commutative _ _).eqTrans (qmul_congr (RationalPolynomialDot.congr f) (.eqRefl _))))

theorem change_prefix (P X B d z : PTm n) (hi : Γ ⊢[PRAAx] lt i h)
    (hj : Γ ⊢[PRAAx] lt j r) (ht : Γ ⊢[PRAAx] le t k) (hk : Γ ⊢[PRAAx] le k l) :
    Γ ⊢[PRAAx] value (cell (changeTable (product P (diagonal X d k l) d h l l) B h t r (d+d))
      i j) (d+d) z ≐ qmul (value X d z) (value (cell (changeTable P B h t r d) i j) d z) := by
  ipra_induct_upto t using [subst_value,subst_cell,subst_changeTable,subst_product,subst_diagonal,subst_qmul]
  · exact (value_zero _ _ _ _ hi hj).eqTrans ((qmul_congr (.eqRefl _)
      (value_zero _ _ _ _ hi hj)).eqTrans (qmul_zero_right _)).eqSymm
  · ipra_step [ih,hu] with [hi,hj,ht,hk] using
      [subst_value,subst_cell,subst_changeTable,subst_product,subst_diagonal,subst_qmul]
    refine (value_succ _ _ _ _ _ hi hj).eqTrans (Prf.eqTrans ?_
      ((qmul_congr (.eqRefl _) (value_succ _ _ _ _ _ hi hj)).eqTrans (qmul_add _ _ _)).eqSymm)
    exact qadd_congr ih ((qmul_congr (product_prefix _ _ _ _ hi (le_trans hu ht) hk)
      (.eqRefl _)).eqTrans (qmul_associative _ _ _))

theorem weighted_changed_prefix (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le k l)
    (hx : Γ ⊢[PRAAx] coefficients p a X (succ d))
    (src : Γ ⊢[PRAAx] weightedTail p b (changeTable P B h k r d) h t r d) :
    Γ ⊢[PRAAx] weightedTail p (multiply a b)
      (changeTable (product P (diagonal X d k l) d h l l) B h k r (d+d)) h t r (d+d) := by
  unfold weightedTail weightedRow
  ipra_enter [hi,hj,ht] with [hp,hk,hx,src] using [subst_prime,subst_weightedTail,subst_cell,
    subst_coefficients,subst_changeTable,subst_product,subst_diagonal,subst_multiply]
  refine RationalWeightedLocal.of_values ?_
    (RationalWeightedConvolution.coefficient_product hp hx (weighted_at src hi hj ht))
  ipra_enter with [hi,hj,hk] using [subst_value,subst_cell,subst_changeTable,subst_product,
    subst_diagonal,RationalPolynomialProductGaussianEmbedding.subst_product]
  exact (change_prefix _ _ _ _ _ hi hj (le_refl _) hk).eqTrans (RationalPolynomialDot.mul _ _ _ _ _).eqSymm

theorem weighted_changed_quotient (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le k l)
    (hn : Γ ⊢[PRAAx] nonzero w) (hx : Γ ⊢[PRAAx] coefficients p w X (succ d))
    (src : Γ ⊢[PRAAx] weightedTail p (divide b w) (changeTable P B h k r d) h t r d) :
    Γ ⊢[PRAAx] weightedTail p b
      (changeTable (product P (diagonal X d k l) d h l l) B h k r (d+d)) h t r (d+d) :=
  RationalIntegralColumns.cancel_factor hn (weighted_changed_prefix hp hk hx src)

#print axioms product_prefix
#print axioms change_prefix
#print axioms weighted_changed_quotient

end LeanProofs.IPRA.Analysis.RationalPolynomialDiagonal
