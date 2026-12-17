import IPRADerivations.Analysis.LinearAlgebra.Local.RationalMatrixAlgebra
import IPRADerivations.Analysis.RationalArithmetic.FiniteProducts.Estimates.GaussianRationalFiniteUpperProduct
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.NaturalProducts
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Totient.PhiLower
import IPRADerivations.Core.InductTactics
import IPRADerivations.Core.RewriteTactics

/-! # Nonvanishing, size and local integrality of rational finite products -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalProductBounds

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.PhiLower (prime_two)
open RationalScalarDeterminantGaussianEmbedding (product subst_product product_zero product_succ
  product_embedding)
open RationalArithmetic (multiply subst_multiply)
open RationalNaturalProducts (multiply_shuffle)
open RationalPrimeValuation (nonzero subst_nonzero value_multiply)
open RationalPrimeValuationOrder (value_one)
open RationalDeterminantPrimeIntegral (integral subst_integral integral_multiply)
open RationalMatrixAlgebra (integral_one)
open RationalGaussianEmbedding (embed subst_embed)
open RationalGaussianRealPart (embedBody)
open GaussianRationalMetric (bounded)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalFiniteUpperProduct (factorsBounded uniform_product_bound)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem nonzero_product (f : PTm 2) (N x : PTm n)
    (h : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N) ⟶
      nonzero (inst2 f (var 0) (Syn.shift x)))) :
    Γ ⊢[PRAAx] nonzero (product f N x) := by
  ipra_induct_upto N (le_QF _ _) using [subst_nonzero,subst_product]
  · ipra_rw [product_zero] using [subst_nonzero]
    exact (value_one two prime_two).andE₁
  · ipra_step [ih,hi] using [subst_nonzero,subst_product]
    ipra_rw [product_succ] using [subst_nonzero]
    exact (value_multiply two _ _ prime_two ih (h.allOpen.wk2.impE hi)).andE₁

theorem product_bound (f : PTm 2) (N x J : PTm n)
    (h : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N) ⟶
      bounded (embed (inst2 f (var 0) (Syn.shift x))) (Syn.shift J) one)) :
    Γ ⊢[PRAAx] bounded (embed (product f N x)) (pw J N) one := by
  refine bound_congr (product_embedding f N x).eqSymm (.eqRefl _) (pw_base_one N)
    (uniform_product_bound (embedBody f) N x J one (le_refl one) ?_)
  simpa only [factorsBounded,embedBody,inst2,subst_embed,Syn.shift,PTm.subst_succ,
    PTm.subst_zero] using h

/-- Each pair of factors may cancel denominators at the prime before
multiplying across indices. Neither product needs to be integral on its own. -/
theorem integral_pair (f : PTm 2) (p N x y : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N) ⟶
      integral (Syn.shift p) (multiply (inst2 f (var 0) (Syn.shift x))
        (inst2 f (var 0) (Syn.shift y))))) :
    Γ ⊢[PRAAx] integral p (multiply (product f N x) (product f N y)) := by
  ipra_induct_upto N (by simp [integral,dvd,neg,Fm.QF]) using
    [subst_integral,subst_multiply,subst_product]
  · ipra_rw [product_zero,product_zero] using [subst_integral,subst_multiply]
    exact integral_multiply p _ _ hp (integral_one p hp) (integral_one p hp)
  · ipra_step [ih,hi] with [hp] using [subst_prime,subst_integral,subst_multiply,subst_product]
    ipra_rw [product_succ,product_succ,multiply_shuffle] using [subst_integral,subst_multiply]
    exact integral_multiply _ _ _ hp ih (h.allOpen.wk2.impE hi)

#print axioms nonzero_product
#print axioms product_bound
#print axioms integral_pair

end LeanProofs.IPRA.Analysis.RationalProductBounds
