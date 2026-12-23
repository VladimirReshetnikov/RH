import IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalPrimeProductReplay

/-! # Coefficients for products of rational terms

An ordinary integral coefficient pays a zero shortfall. A single extra
power of the prime can cover the shortfall for the entire product.
For a general rational coefficient, include its own valuation in the test.
These constructions work at any model point. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.Analysis.RationalPrimeMatrixReplay

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalArgmin (rationalEq)
open RationalArithmetic (multiply)
open RationalDeterminantPrimeIntegral (integral)
open RationalFiniteProduct (product)
open RationalPrimeSumFloor (atLeast)
open RationalPrimeValuation (ratio value value_ratio)
open RationalPrimeValuationOrder (atLeast_mono atLeast_multiply atLeast_zero_of_integral)

variable {M : PRAModel} {x : M.V}

theorem weighted_integral (f : PTm 2) (p L y z c : PTm 1) (k : ZT 1)
    (hp : prime p ∈ theory M x)
    (eq : rationalEq y (multiply c (product f L z)) ∈ theory M x)
    (hc : integral p c ∈ theory M x)
    (terms : ∀ j : PTm 1, lt j L ∈ theory M x → atLeast p k (inst2 f j z) ∈ theory M x) :
    weightedProduct (theory M x) p L y k := by
  refine ⟨f,z,c,ZT.ofNat zero,eq,?_,?_⟩
  · ipra_derive [hp,hc]
    exact atLeast_mono (by ipra_zle 0) (atLeast_zero_of_integral hp hc)
  intro j hj
  ipra_derive [row := terms j hj]
  exact atLeast_mono (by ipra_zle 0) row

/-- The coefficient can have a denominator if the extra power covers it as well. -/
theorem weighted_power_of_floor (f : PTm 2) (p L y z c J : PTm 1) (k w : ZT 1)
    (hp : prime p ∈ theory M x)
    (eq : rationalEq y (multiply (multiply c (ratio p J zero)) (product f L z)) ∈ theory M x)
    (hc : atLeast p (ZT.ofNat L*w - ZT.ofNat J) c ∈ theory M x)
    (terms : ∀ j : PTm 1, lt j L ∈ theory M x → atLeast p (k-w) (inst2 f j z) ∈ theory M x) :
    weightedProduct (theory M x) p L y k := by
  refine ⟨f,z,multiply c (ratio p J zero),w,eq,?_,terms⟩
  ipra_derive [hp,hc]
  have e : _ ⊢[PRAAx] ZT.eq (value p (ratio p J zero)) (ZT.ofNat J) :=
    (value_ratio p J zero hp).andE₂
  refine atLeast_mono ?_ (atLeast_multiply (y := ratio p J zero) (l := value p (ratio p J zero))
    hp hc (.impI (IntOrder.zle_refl _)))
  ipra_zle 0 with ZT.toZ_eq e

theorem weighted_prime_power (f : PTm 2) (p L y z c J w : PTm 1) (k : ZT 1)
    (hp : prime p ∈ theory M x)
    (eq : rationalEq y (multiply (multiply c (ratio p J zero)) (product f L z)) ∈ theory M x)
    (hc : integral p c ∈ theory M x) (paid : le (L*w) J ∈ theory M x)
    (terms : ∀ j : PTm 1, lt j L ∈ theory M x →
      atLeast p (k - ZT.ofNat w) (inst2 f j z) ∈ theory M x) :
    weightedProduct (theory M x) p L y k := by
  refine weighted_power_of_floor f p L y z c J k (ZT.ofNat w) hp eq ?_ terms
  ipra_derive [hp,hc,paid]
  exact atLeast_mono (by ipra_zle sl paid) (atLeast_zero_of_integral hp hc)

#print axioms weighted_integral
#print axioms weighted_power_of_floor
#print axioms weighted_prime_power

end LeanProofs.IPRA.Analysis.RationalPrimeMatrixReplay
