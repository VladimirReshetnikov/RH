import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLastFactor
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalWeightedQuotient
import IPRADerivations.Analysis.Polynomials.Products.RationalWeightComparison

/-! # Signed valuation budgets for quotient coefficients

A power of the numerator weight and the last invariant factor of
the denominator have additive costs. Both the numerator weight and
the requested weight may have negative valuation. -/

set_option autoImplicit false
set_option maxHeartbeats 240000

namespace LeanProofs.IPRA.Analysis

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open GaussianPolynomialMonicCompanion (rowShape)
open RationalDivision (divide)
open RationalLocalInversion (lastFactor_nonzero lastFactor_le)
open RationalMatrixAlgebra (integralRect_of_integralMatrix)
open RationalMonicScalarNorm (norm)
open RationalPrimeValuation (nonzero value value_power)
open RationalPrimeValuationOrder (value_divide integral_divide_of_le zle_congr)
open RationalScalarPowerGaussianEmbedding (power)
open RationalWeightedLocal (weightLe subst_weightLe)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p q w a d k F A B m : PTm n}

namespace RationalWeightedCompanion

theorem weaken (hp : Γ ⊢[PRAAx] prime p) (price : Γ ⊢[PRAAx] weightLe p a q)
    (src : Γ ⊢[PRAAx] rows p a A m) : Γ ⊢[PRAAx] rows p q A m := by
  unfold rows
  ipra_enter [hi] with [hp,price,src] using [subst_prime,subst_weightLe,subst_rows]
  exact RationalWeightedLocal.weaken hp price (get _ _ _ _ _ src hi)

theorem power_cost (hp : Γ ⊢[PRAAx] prime p)
    (ha : Γ ⊢[PRAAx] nonzero a) (hd : Γ ⊢[PRAAx] nonzero d)
    (hq : Γ ⊢[PRAAx] nonzero q)
    (src : Γ ⊢[PRAAx] rows p (power a k) A m)
    (bound : Γ ⊢[PRAAx] zle (ZT.ofNat k * value p a + value p d) (value p q)) :
    Γ ⊢[PRAAx] rows p (divide q d) A m := by
  have t := value_power p a k hp ha
  have v := value_divide p q d hp hq hd
  have paid : Γ ⊢[PRAAx] zle (ZT.ofNat k * value p a) (value p q - value p d) := by
    ipra_zle zsl bound
  exact weaken hp (.andI t.andE₁ (integral_divide_of_le hp t.andE₁
    (.impI (zle_congr t.andE₂.eqSymm v.andE₂.eqSymm paid).wk))) src

#print axioms power_cost

end RationalWeightedCompanion

namespace RationalMonicQuotient

theorem cost_bound (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (hf : Γ ⊢[PRAAx] rowShape F m zero) (hb : Γ ⊢[PRAAx] rowShape B m zero)
    (f : Γ ⊢[PRAAx] RationalIntegralCompanion.rows p F m)
    (b : Γ ⊢[PRAAx] RationalIntegralCompanion.rows p B m)
    (nz : Γ ⊢[PRAAx] nonzero (norm F B m)) :
    Γ ⊢[PRAAx] nonzero (cost p F B m) ⋏ zle (value p (cost p F B m)) (value p (norm F B m)) := by
  have int := integralRect_of_integralMatrix
    (RationalIntegralMultiplicationMatrix.matrix p F B m hp hm hf hb f b)
  exact .andI (lastFactor_nonzero hp hm int nz) (lastFactor_le hp hm int nz)

#print axioms cost_bound

end RationalMonicQuotient

end LeanProofs.IPRA.Analysis
