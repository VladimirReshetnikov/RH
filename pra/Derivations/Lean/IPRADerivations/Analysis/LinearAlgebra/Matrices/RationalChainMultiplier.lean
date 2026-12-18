import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.ProductValues
import IPRADerivations.Core.LinearCombination

/-! # Multiplying a scalar correction by individual correction factors -/

set_option autoImplicit false
set_option maxHeartbeats 480000

namespace LeanProofs.IPRA.Analysis.RationalChainVolume

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.PhiLower (prime_two)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalArithmetic (multiply subst_multiply)
open RationalPrimeValuation (nonzero value value_power value_multiply)
open RationalProductValues (regular total value_product)
open RationalScalarDeterminantGaussianEmbedding (product subst_product)
open RationalScalarPowerGaussianEmbedding (power subst_power)

variable {n : ℕ} {Γ : List (Fm PTm n)} {h : PTm 2} {h₀ N u p : PTm n}

def multiplier (h : PTm 2) (h₀ k N u : PTm n) := multiply (power h₀ k) (product h N u)

ipra_subst multiplier [subst_multiply,subst_power,subst_product]

theorem value_multiplier (k : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h₀nz : Γ ⊢[PRAAx] nonzero h₀) (hnz : Γ ⊢[PRAAx] regular h N u) :
    Γ ⊢[PRAAx] nonzero (multiplier h h₀ k N u) ⋏
      ZT.eq (value p (multiplier h h₀ k N u)) (ZT.ofNat k*value p h₀ + total h p N u) := by
  have t := value_power p _ k hp h₀nz
  have a := value_product hp hnz
  have v := value_multiply p _ _ hp t.andE₁ a.andE₁
  unfold multiplier
  refine .andI v.andE₁ ?_
  ipra_lc ZT.toZ_eq v.andE₂ + ZT.toZ_eq t.andE₂ + ZT.toZ_eq a.andE₂

theorem nonzero_multiplier (k : PTm n)
    (h₀nz : Γ ⊢[PRAAx] nonzero h₀) (hnz : Γ ⊢[PRAAx] regular h N u) :
    Γ ⊢[PRAAx] nonzero (multiplier h h₀ k N u) :=
  (value_multiplier k prime_two h₀nz hnz).andE₁

#print axioms value_multiplier
#print axioms nonzero_multiplier

end LeanProofs.IPRA.Analysis.RationalChainVolume
