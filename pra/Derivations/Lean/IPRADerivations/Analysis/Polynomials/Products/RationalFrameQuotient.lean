import IPRADerivations.Analysis.Polynomials.Products.RationalFrameWeights

/-! # Allocate a prescribed weight between the two factors

If a clears the outer polynomial matrix, it suffices to clear
the coordinates with q/a. No normalization of q is required. -/

set_option autoImplicit false
set_option maxHeartbeats 700000

namespace LeanProofs.IPRA.Analysis

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (subst_entry)
open GaussianPolynomialDeterminantTerms (subst_cell)
open RationalAlgebra (multiply_commutative multiply_congr)
open RationalArithmetic (multiply subst_multiply)
open RationalDivision (divide multiply_divide_cancel multiply_recode_left subst_reciprocal)
open RationalGraphColumns (onFrame weighted_inverse product_of_inverse)
open RationalIntegralColumns (weightedTail weightedRow weighted_at subst_weightedTail)
open RationalPolynomialMatrix (product)
open RationalPrimeValuation (nonzero subst_nonzero)
open RationalWeightedDot (product_tail)
open RationalWeightedLocal (coefficients weighted subst_weighted)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {p a q x A D F T h k l m d : PTm n}

theorem RationalWeightedLocal.cancel_factor (ha : Γ ⊢[PRAAx] nonzero a)
    (h : Γ ⊢[PRAAx] weighted p (multiply a (divide q a)) x) :
    Γ ⊢[PRAAx] weighted p q x := by
  have eq := (multiply_commutative a _).eqTrans (multiply_divide_cancel q a ha)
  exact RationalIntegralBuffers.transfer _
    ((multiply_congr eq (.eqRefl x)).eqTrans (multiply_recode_left _ _)).eqSymm h

theorem RationalIntegralColumns.cancel_factor (ha : Γ ⊢[PRAAx] nonzero a)
    (src : Γ ⊢[PRAAx] weightedTail p (multiply a (divide q a)) A h k l d) :
    Γ ⊢[PRAAx] weightedTail p q A h k l d := by
  unfold weightedTail weightedRow coefficients
  ipra_enter [hi,hj,hk,hu] with [ha,src] using [subst_nonzero,subst_weightedTail,
    subst_multiply,divide,subst_reciprocal,subst_weighted,subst_entry,subst_cell]
  exact RationalWeightedLocal.cancel_factor ha
    (RationalWeightedLocal.get _ _ _ _ _ (weighted_at src hi hj hk) hu)

theorem RationalGraphColumns.onFrame_quotient (hp : Γ ⊢[PRAAx] prime p)
    (ha : Γ ⊢[PRAAx] nonzero a) (outer : Γ ⊢[PRAAx] weightedTail p a T h zero l d)
    (inner : Γ ⊢[PRAAx] onFrame p (divide q a) D F l m d) :
    Γ ⊢[PRAAx] onFrame p q (product T D d h l m) F h m (d+d) :=
  product_of_inverse hp (RationalIntegralColumns.cancel_factor ha (product_tail hp outer (weighted_inverse inner)))

#print axioms RationalIntegralColumns.cancel_factor
#print axioms RationalGraphColumns.onFrame_quotient

end LeanProofs.IPRA.Analysis
