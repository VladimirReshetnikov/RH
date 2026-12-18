import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalChainMultiplier
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalChainValuation
import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.WeightedRatios

/-! # Local charge of the full volume ratio

Multiply the scalar charge by the common dimension, then sum all
individual charges. Only one multiplier occurs in the correction. -/

set_option autoImplicit false
set_option maxHeartbeats 730000
set_option maxRecDepth 14500

namespace LeanProofs.IPRA.Analysis.RationalChainVolume

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalArgmin (rationalEq)
open RationalArithmetic (multiply)
open RationalDivision (divide)
open RationalPrimeValuation (nonzero value value_multiply)
open RationalPrimeValuationOrder (value_divide)
open RationalProductValues (regular charges weighted_ratios)
open RationalScalarDeterminantGaussianEmbedding (product)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A D A' D' h : PTm 2} {R : ZB}
  {p k N x y c c' Z Z' h₀ u z S : PTm n} {b : ZT n}

theorem signed_cap (hp : Γ ⊢[PRAAx] prime p)
    (ha : Γ ⊢[PRAAx] regular A N x) (hd : Γ ⊢[PRAAx] regular D N x)
    (hc : Γ ⊢[PRAAx] nonzero c)
    (ha' : Γ ⊢[PRAAx] regular A' N y) (hd' : Γ ⊢[PRAAx] regular D' N y)
    (hc' : Γ ⊢[PRAAx] nonzero c')
    (same : Γ ⊢[PRAAx] rationalEq (product A N x) (product A' N y))
    (e : Γ ⊢[PRAAx] rationalEq Z (volume A D c k N x))
    (e' : Γ ⊢[PRAAx] rationalEq Z' (volume A' D' c' k N y))
    (h₀nz : Γ ⊢[PRAAx] nonzero h₀) (hnz : Γ ⊢[PRAAx] regular h N u)
    (scalar : Γ ⊢[PRAAx] zle (-(ZT.ofNat S*value p (multiply (divide c c') h₀))) b)
    (costs : Γ ⊢[PRAAx] charges D D' h R p N S x y u z) :
    let q := multiplier h h₀ k N u
    Γ ⊢[PRAAx] nonzero q ⋏ zle (-(ZT.ofNat S*value p (divide Z Z')))
      (R.sum N z + ZT.ofNat k*b + ZT.ofNat S*value p q) := by
  have v := value_ratio hp ha hd hc ha' hd' hc' same e e'
  have r := value_multiply _ _ _ hp (value_divide _ _ _ hp hc hc').andE₁ h₀nz
  have m := value_multiplier k hp h₀nz hnz
  have t := weighted_ratios hp hd hd' hnz costs
  refine .andI m.andE₁ ?_
  ipra_zle zsl t + 𝔞 k * zsl scalar with
    𝔞 S * (ZT.toZ_eq v.andE₂ + ZT.toZ_eq m.andE₂ - 𝔞 k * ZT.toZ_eq r.andE₂)

#print axioms signed_cap

end LeanProofs.IPRA.Analysis.RationalChainVolume
