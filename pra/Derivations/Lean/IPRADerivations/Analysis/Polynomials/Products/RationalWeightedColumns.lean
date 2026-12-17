import IPRADerivations.Analysis.Polynomials.Products.RationalWeightedConvolution
import IPRADerivations.Analysis.Polynomials.Products.RationalIntegralColumns

/-! # Complementary local weights on polynomial columns

A common multiplier on the coefficients of the last columns can
cancel the inverse multiplier on a polynomial scaling those columns.
The resulting products have integral coefficients at the prime. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalIntegralColumns

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open Primes (prime)
open RationalAlgebra (multiply_congr)
open RationalArithmetic (multiply subst_multiply)
open RationalDivision (multiply_one_left)
open RationalGaussianEmbedding (scalarOne subst_scalarOne)
open RationalIntegralBuffers (coefficients subst_coefficients transfer)
open RationalNormalForm (normalize_fixed_point)
open RationalPolynomialProductGaussianEmbedding (product subst_product product_coefficient_well_formed)
open RationalWeightedConvolution (convolution)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p a b A X h k l d e t i : PTm n}

theorem product_of_inverse_weights (hp : Γ ⊢[PRAAx] prime p)
    (inv : Γ ⊢[PRAAx] multiply a b ≐ scalarOne)
    (ha : Γ ⊢[PRAAx] RationalWeightedLocal.coefficients p a A (succ d))
    (hx : Γ ⊢[PRAAx] RationalWeightedLocal.coefficients p b X (succ e)) :
    Γ ⊢[PRAAx] coefficients p (product A X d e) (succ (d+e)) := by
  unfold coefficients
  ipra_enter [hi] with [hp,inv,ha,hx] using [Fermat.subst_prime,subst_multiply,
    subst_scalarOne,RationalWeightedLocal.subst_coefficients,subst_product]
  have bound := Common.le_of_lt_succ hi
  have prod := convolution _ _ _ _ _ _ _ _ hp ha hx bound
  have reduced := product_coefficient_well_formed (Syn.shift A) (Syn.shift X) _ _ _ bound
  refine transfer _ (Prf.eqSymm ?_) prod
  exact (multiply_congr inv (.eqRefl _)).eqTrans
    ((multiply_one_left _).eqTrans (normalize_fixed_point _ reduced))

def weightedRow (p a A k l d t : PTm n) := Fm.all
  (lt (var 0) (Syn.shift l) ⟶ le (Syn.shift k) (var 0) ⟶
    RationalWeightedLocal.coefficients (Syn.shift p) (Syn.shift a)
      (cell (Syn.shift A) (Syn.shift t) (var 0)) (succ (Syn.shift d)))

def weightedTail (p a A h k l d : PTm n) := Fm.all
  (lt (var 0) (Syn.shift h) ⟶ weightedRow (Syn.shift p) (Syn.shift a) (Syn.shift A)
    (Syn.shift k) (Syn.shift l) (Syn.shift d) (var 0))

ipra_subst weightedRow [subst_cell,RationalWeightedLocal.subst_coefficients,Syn.subst_shift,Syn.shift_subst]
ipra_subst weightedTail [subst_weightedRow,Syn.subst_shift,Syn.shift_subst]

theorem weighted_at (src : Γ ⊢[PRAAx] weightedTail p a A h k l d)
    (ht : Γ ⊢[PRAAx] lt t h) (hi : Γ ⊢[PRAAx] lt i l) (hj : Γ ⊢[PRAAx] le k i) :
    Γ ⊢[PRAAx] RationalWeightedLocal.coefficients p a (cell A t i) (succ d) := by
  ipra_specialize src at t as row with [ht] using [weightedTail,subst_weightedRow]
  ipra_elim row at i with [hi,hj] using [weightedRow,RationalWeightedLocal.subst_coefficients,subst_cell]

theorem auxiliary_of_weights (hp : Γ ⊢[PRAAx] prime p)
    (inv : Γ ⊢[PRAAx] multiply a b ≐ scalarOne)
    (ha : Γ ⊢[PRAAx] weightedTail p a A h k l d)
    (hx : Γ ⊢[PRAAx] RationalWeightedLocal.coefficients p b X (succ d)) :
    Γ ⊢[PRAAx] auxiliary p A X h k l d := by
  unfold auxiliary auxiliaryRow
  ipra_enter [ht,hi,hj] with [hp,inv,ha,hx] using [Fermat.subst_prime,subst_multiply,subst_scalarOne,
    subst_weightedTail,RationalWeightedLocal.subst_coefficients,subst_product,subst_cell,subst_coefficients]
  exact product_of_inverse_weights hp inv (weighted_at ha ht hi hj) hx

#print axioms product_of_inverse_weights
#print axioms auxiliary_of_weights

end LeanProofs.IPRA.Analysis.RationalIntegralColumns
