import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.RatioPowers
import IPRADerivations.Analysis.RationalArithmetic.FiniteProducts.RationalFiniteProduct
import IPRADerivations.Core.SumOrder

/-! # Products of ratios of powers of a single prime

Collect the numerator and denominator exponents independently. The
three input arrays need only agree on the indicated prefix. -/

set_option autoImplicit false
set_option maxHeartbeats 560000

namespace LeanProofs.IPRA.Analysis.RationalRatioPowers

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open RationalAlgebra (multiply_congr)
open RationalFiniteProduct (product subst_product product_zero product_succ)
open RationalPrimeValuation (ratio subst_ratio)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem ratio_product_sum (f a b : PTm 2) (p N x y z : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      inst2 f (var 0) (Syn.shift x) ≐ ratio (Syn.shift p)
        (inst2 a (var 0) (Syn.shift y)) (inst2 b (var 0) (Syn.shift z)))) :
    Γ ⊢[PRAAx] product f N x ≐ ratio p (ap2 (sumF a) N y) (ap2 (sumF b) N z) := by
  ipra_induct_upto N using [subst_product,subst_ratio]
  · ipra_rw [sum_zero a,sum_zero b] using [subst_ratio]
    exact (product_zero _ _).eqTrans (cancel_ratio _ _ hp).eqSymm
  · ipra_step [ih,hi] with [hp] using [subst_prime,subst_product,subst_ratio]
    ipra_rw [sum_succ' a,sum_succ' b] using [subst_ratio]
    exact (product_succ _ _ _).eqTrans ((multiply_congr ih (h.allOpen.wk2.impE hi)).eqTrans
      (RationalRatioPowers.add _ _ _ _ _ hp))

/-- Each of the N factors contributes the same denominator exponent u. -/
theorem ratio_product_uniform (f a : PTm 2) (p N x y u : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      inst2 f (var 0) (Syn.shift x) ≐ ratio (Syn.shift p) (inst2 a (var 0) (Syn.shift y)) (Syn.shift u))) :
    Γ ⊢[PRAAx] product f N x ≐ ratio p (ap2 (sumF a) N y) (N*u) := by
  refine (ratio_product_sum f a (var 1) p N x y u hp ?_).eqTrans ?_
  · simpa [inst2] using h
  · ipra_rw [sum_const_param] using [subst_ratio]

#print axioms ratio_product_sum
#print axioms ratio_product_uniform

end LeanProofs.IPRA.Analysis.RationalRatioPowers
