import IPRADerivations.Analysis.Polynomials.Products.RationalWeightComparison
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPrimeValuationOrder

/-! # Comparing local multipliers by signed valuation

The product and quotient rules keep track of nonvanishing together
with the valuation, so they can be applied to nested expressions. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalWeightedLocal

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalArithmetic (multiply)
open RationalDivision (divide reciprocal)
open RationalGaussianEmbedding (scalarOne)
open RationalPrimeValuation (nonzero value value_multiply)
open RationalPrimeValuationOrder (integral_divide_of_le value_divide value_one value_reciprocal zle_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p a b : PTm n} {s t : ZT n}

theorem product_value (hp : Γ ⊢[PRAAx] prime p)
    (ha : Γ ⊢[PRAAx] nonzero a ⋏ ZT.eq (value p a) s)
    (hb : Γ ⊢[PRAAx] nonzero b ⋏ ZT.eq (value p b) t) :
    Γ ⊢[PRAAx] nonzero (multiply a b) ⋏ ZT.eq (value p (multiply a b)) (s+t) := by
  have h := value_multiply _ _ _ hp ha.andE₁ hb.andE₁
  refine .andI h.andE₁ (ZT.derive ?_)
  rw [ZT.toZ_eq h.andE₂,ZT.toZ_add,ZT.toZ_eq ha.andE₂,ZT.toZ_eq hb.andE₂,ZT.toZ_add]

theorem reciprocal_value (hp : Γ ⊢[PRAAx] prime p)
    (ha : Γ ⊢[PRAAx] nonzero a ⋏ ZT.eq (value p a) s) :
    Γ ⊢[PRAAx] nonzero (reciprocal a) ⋏ ZT.eq (value p (reciprocal a)) (-s) := by
  have h := value_reciprocal p a hp ha.andE₁
  refine .andI h.andE₁ (ZT.derive ?_)
  rw [ZT.toZ_eq h.andE₂,ZT.toZ_neg,ZT.toZ_eq ha.andE₂,ZT.toZ_neg]

theorem quotient_value (hp : Γ ⊢[PRAAx] prime p)
    (ha : Γ ⊢[PRAAx] nonzero a ⋏ ZT.eq (value p a) s)
    (hb : Γ ⊢[PRAAx] nonzero b ⋏ ZT.eq (value p b) t) :
    Γ ⊢[PRAAx] nonzero (divide a b) ⋏ ZT.eq (value p (divide a b)) (s-t) := by
  have h := value_divide _ _ _ hp ha.andE₁ hb.andE₁
  refine .andI h.andE₁ (ZT.derive ?_)
  rw [ZT.toZ_eq h.andE₂,ZT.toZ_sub,ZT.toZ_eq ha.andE₂,ZT.toZ_eq hb.andE₂,ZT.toZ_sub]

theorem weightLe_of_value (hp : Γ ⊢[PRAAx] prime p)
    (ha : Γ ⊢[PRAAx] nonzero a ⋏ ZT.eq (value p a) s)
    (hb : Γ ⊢[PRAAx] nonzero b ⋏ ZT.eq (value p b) t)
    (e : Γ ⊢[PRAAx] zle s t) : Γ ⊢[PRAAx] weightLe p a b :=
  .andI ha.andE₁ (integral_divide_of_le hp ha.andE₁
    (.impI (zle_congr ha.andE₂.eqSymm hb.andE₂.eqSymm e).wk))

theorem one_of_value (hp : Γ ⊢[PRAAx] prime p)
    (ha : Γ ⊢[PRAAx] nonzero a ⋏ ZT.eq (value p a) s)
    (e : Γ ⊢[PRAAx] zle (ZT.ofNat zero) s) : Γ ⊢[PRAAx] weighted p a scalarOne :=
  weaken hp (weightLe_of_value hp (value_one _ hp) ha e)
    (ordinary _ _ hp (RationalIntegralBuffers.integer _ _ hp))

#print axioms product_value
#print axioms reciprocal_value
#print axioms quotient_value
#print axioms weightLe_of_value
#print axioms one_of_value

end LeanProofs.IPRA.Analysis.RationalWeightedLocal
