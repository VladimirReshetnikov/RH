import IPRADerivations.Analysis.RationalArithmetic.Representations.RationalPrimeFactors
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPrimeValuationOrder
import IPRADerivations.Core.CertificateTactics

/-! # Removing two normalization factors from a local ratio bound -/

set_option autoImplicit false
set_option maxHeartbeats 570000

namespace LeanProofs.IPRA.Analysis.RationalPrimeFactors

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalArgmin (rationalEq)
open RationalArithmetic (multiply)
open RationalDivision (divide)
open RationalPrimeValuation (nonzero value value_multiply)
open RationalPrimeValuationOrder (value_divide)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p S G G' D D' t t' h : PTm n} {l b : ZT n}

theorem scaled_ratio (hp : Γ ⊢[PRAAx] prime p)
    (hg : Γ ⊢[PRAAx] nonzero G) (hg' : Γ ⊢[PRAAx] nonzero G')
    (e : Γ ⊢[PRAAx] rationalEq G (multiply D t))
    (e' : Γ ⊢[PRAAx] rationalEq G' (multiply D' t'))
    (test : let r := multiply (divide G G') h
      Γ ⊢[PRAAx] nonzero r ⋏ zle l (value p r))
    (cost : Γ ⊢[PRAAx] zle (ZT.ofNat S*(value p t - value p t' - l)) b) :
    Γ ⊢[PRAAx] nonzero D ⋏ nonzero D' ⋏
      zle (-(ZT.ofNat S*value p (multiply (divide D D') h))) b := by
  have a := values _ _ _ _ hp hg e
  have a' := values _ _ _ _ hp hg' e'
  have u := (factors _ _ test.andE₁).andE₂
  have d := value_divide _ _ _ hp a.andE₁ a'.andE₁
  have g := value_divide _ _ _ hp hg hg'
  have m := value_multiply _ _ _ hp d.andE₁ u
  have r := value_multiply _ _ _ hp g.andE₁ u
  refine .andI a.andE₁ (.andI a'.andE₁ ?_)
  ipra_zle zsl cost + 𝔞 S * zsl test.andE₂ with
    𝔞 S * (ZT.toZ_eq m.andE₂ - ZT.toZ_eq r.andE₂ + ZT.toZ_eq d.andE₂ - ZT.toZ_eq g.andE₂ -
      ZT.toZ_eq a.andE₂.andE₂ + ZT.toZ_eq a'.andE₂.andE₂)

#print axioms scaled_ratio

end LeanProofs.IPRA.Analysis.RationalPrimeFactors
