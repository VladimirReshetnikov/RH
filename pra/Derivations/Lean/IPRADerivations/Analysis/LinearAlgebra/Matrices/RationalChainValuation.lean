import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalChainVolume
import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.ProductRatios
import IPRADerivations.Core.LinearCombination

/-! # Comparing the prime valuations of two chains

The normalization constants may differ term by term. When their products
agree, only the ratio of the two global multipliers and the individual
volume ratios contribute to the valuation of the full ratio. -/

set_option autoImplicit false
set_option maxHeartbeats 710000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalChainVolume

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalArgmin (rationalEq)
open RationalDivision (divide)
open RationalPrimeValuation (nonzero value value_power value_multiply congr_value)
open RationalPrimeValuationOrder (value_divide)
open RationalProductValues (regular total value_product quotients total_quotients)
open RationalScalarDeterminantGaussianEmbedding (product)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A D A' D' : PTm 2}
  {p k N x y c c' Z Z' : PTm n}

theorem value_volume (hp : Γ ⊢[PRAAx] prime p)
    (ha : Γ ⊢[PRAAx] regular A N x) (hd : Γ ⊢[PRAAx] regular D N x)
    (hc : Γ ⊢[PRAAx] nonzero c)
    (h : Γ ⊢[PRAAx] rationalEq Z (volume A D c k N x)) :
    Γ ⊢[PRAAx] nonzero Z ⋏ ZT.eq (value p Z)
      (ZT.ofNat k * value p (divide c (product A N x)) + total D p N x) := by
  have a := value_product hp ha
  have d := value_product hp hd
  have r := value_divide p _ _ hp hc a.andE₁
  have t := value_power p _ k hp r.andE₁
  have v := value_multiply p _ _ hp t.andE₁ d.andE₁
  unfold volume at h
  have w := congr_value p _ _ hp v.andE₁ h
  refine .andI w.andE₁ ?_
  ipra_lc ZT.toZ_eq w.andE₂ + ZT.toZ_eq v.andE₂ + ZT.toZ_eq t.andE₂ + ZT.toZ_eq d.andE₂

theorem value_ratio (hp : Γ ⊢[PRAAx] prime p)
    (ha : Γ ⊢[PRAAx] regular A N x) (hd : Γ ⊢[PRAAx] regular D N x)
    (hc : Γ ⊢[PRAAx] nonzero c)
    (ha' : Γ ⊢[PRAAx] regular A' N y) (hd' : Γ ⊢[PRAAx] regular D' N y)
    (hc' : Γ ⊢[PRAAx] nonzero c')
    (same : Γ ⊢[PRAAx] rationalEq (product A N x) (product A' N y))
    (h : Γ ⊢[PRAAx] rationalEq Z (volume A D c k N x))
    (h' : Γ ⊢[PRAAx] rationalEq Z' (volume A' D' c' k N y)) :
    Γ ⊢[PRAAx] nonzero (divide Z Z') ⋏ ZT.eq (value p (divide Z Z'))
      (ZT.ofNat k * value p (divide c c') + total (quotients D D') p N (pairT x y)) := by
  have e := congr_value p _ _ hp (value_product hp ha').andE₁ same
  have u := value_divide p _ _ hp hc e.andE₁
  have v := value_divide p _ _ hp hc' (value_product hp ha').andE₁
  have w := value_divide p _ _ hp hc hc'
  have a := value_volume hp ha hd hc h
  have b := value_volume hp ha' hd' hc' h'
  have d := value_divide p _ _ hp a.andE₁ b.andE₁
  refine .andI d.andE₁ ?_
  ipra_lc ZT.toZ_eq d.andE₂ + ZT.toZ_eq a.andE₂ - ZT.toZ_eq b.andE₂ +
    𝔞 k * (ZT.toZ_eq u.andE₂ - ZT.toZ_eq v.andE₂ - ZT.toZ_eq w.andE₂ - ZT.toZ_eq e.andE₂) -
    ZT.toZ_eq (total_quotients hp hd hd')

#print axioms value_volume
#print axioms value_ratio

end LeanProofs.IPRA.Analysis.RationalChainVolume
