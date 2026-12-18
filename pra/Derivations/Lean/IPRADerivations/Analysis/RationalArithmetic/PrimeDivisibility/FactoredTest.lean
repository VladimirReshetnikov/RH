import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPrimeValuationOrder
import IPRADerivations.Analysis.RationalArithmetic.Representations.RationalPrimeFactors
import IPRADerivations.Core.LinearCombination

/-! # Finite valuation tests from a factored pairing

Suppose C I/u = K W (c A), with C integral at p. The sample A
may be chosen using a sum and the factor W using a permutation.
An upper bound for the valuation of c s transfers to I whenever
the chosen sample has valuation no greater than that of s. -/

set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 10000

namespace LeanProofs.IPRA.Analysis.RationalFactoredTest

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalArgmin (rationalEq)
open RationalArithmetic (multiply)
open RationalDeterminantPrimeIntegral (integral)
open RationalDivision (divide)
open RationalPrimeFactors (factors)
open RationalPrimeValuation (nonzero value value_multiply congr_value value_power)
open RationalPrimeValuationOrder (atLeast_zero_of_integral nonzero_of_nonzero_divide value_divide)
open RationalScalarPowerGaussianEmbedding (power)

variable {n : ℕ} {Γ : List (Fm PTm n)}
  {p K W s c A C I u N L : PTm n} {t : ZT n}
  (hp : Γ ⊢[PRAAx] prime p)
  (hk : Γ ⊢[PRAAx] nonzero K)
  (hw : Γ ⊢[PRAAx] nonzero W)
  (depth : Γ ⊢[PRAAx] nonzero (multiply c s) ⋏ zle (value p (multiply c s)) t)
  (sample : Γ ⊢[PRAAx] nonzero A ⋏ zle (value p A) (value p s))
  (int : Γ ⊢[PRAAx] integral p C)
  (eq : Γ ⊢[PRAAx] rationalEq (divide (multiply C I) u)
    (multiply (multiply K W) (multiply c A)))

include hp hk hw depth sample int eq

theorem valuation :
    Γ ⊢[PRAAx] nonzero I ⋏ nonzero u ⋏
      zle (value p I) (value p K + value p u + value p W + t) := by
  have a := factors _ _ depth.andE₁
  have b := value_multiply p _ _ hp a.andE₁ a.andE₂
  have d := value_multiply p _ _ hp a.andE₁ sample.andE₁
  have e := value_multiply p _ _ hp hk hw
  have f := value_multiply p _ _ hp e.andE₁ d.andE₁
  have g := congr_value p _ _ hp f.andE₁ eq
  have h := nonzero_of_nonzero_divide g.andE₁
  have i := factors _ _ h.andE₁
  have j := value_divide p _ _ hp h.andE₁ h.andE₂
  have k := value_multiply p _ _ hp i.andE₁ i.andE₂
  have l := (atLeast_zero_of_integral hp int).impE i.andE₁
  refine .andI i.andE₂ (.andI h.andE₂ ?_)
  ipra_zle zsl depth.andE₂ + zsl sample.andE₂ + zsl l with
    ZT.toZ_eq k.andE₂ + ZT.toZ_eq j.andE₂ - ZT.toZ_eq g.andE₂ - ZT.toZ_eq f.andE₂ -
    ZT.toZ_eq e.andE₂ - ZT.toZ_eq d.andE₂ + ZT.toZ_eq b.andE₂

/-- Retain the family size on both sides to avoid taking roots. -/
theorem of_average {e : ZT n}
    (avg : Γ ⊢[PRAAx] zle (ZT.ofNat N * value p W) e) :
    Γ ⊢[PRAAx] nonzero I ⋏ nonzero u ⋏
      zle (ZT.ofNat N * value p I) (ZT.ofNat N * (value p (multiply K u) + t) + e) := by
  have h := valuation hp hk hw depth sample int eq
  have v := value_multiply p _ _ hp hk h.andE₂.andE₁
  refine .andI h.andE₁ (.andI h.andE₂.andE₁ ?_)
  ipra_zle 𝔞 N * zsl h.andE₂.andE₂ + zsl avg with 𝔞 N * ZT.toZ_eq v.andE₂

theorem of_factor (hl : Γ ⊢[PRAAx] nonzero L)
    (le : Γ ⊢[PRAAx] zle (value p W) (value p L)) :
    Γ ⊢[PRAAx] nonzero I ⋏ nonzero u ⋏
      zle (value p I) (value p (multiply (multiply K L) u) + t) := by
  have h := valuation hp hk hw depth sample int eq
  have v := value_multiply p _ _ hp hk hl
  have w := value_multiply p _ _ hp v.andE₁ h.andE₂.andE₁
  refine .andI h.andE₁ (.andI h.andE₂.andE₁ ?_)
  ipra_zle zsl h.andE₂.andE₂ + zsl le with ZT.toZ_eq v.andE₂ + ZT.toZ_eq w.andE₂

omit hk hw depth sample int eq in
/-- Combining two independent tests with a common u pays for u². -/
theorem pair {x y J : PTm n} {r : ZT n}
    (hx : Γ ⊢[PRAAx] nonzero x) (hy : Γ ⊢[PRAAx] nonzero y)
    (left : Γ ⊢[PRAAx] nonzero I ⋏ nonzero u ⋏
      zle (value p I) (value p (multiply x u) + t))
    (right : Γ ⊢[PRAAx] nonzero J ⋏ nonzero u ⋏
      zle (value p J) (value p (multiply y u) + r)) :
    Γ ⊢[PRAAx] nonzero (multiply I J) ⋏ nonzero (multiply x y) ⋏ nonzero u ⋏
      zle (value p (multiply I J)) (value p (multiply (multiply x y) (power u two)) + (t + r)) := by
  have hu := left.andE₂.andE₁
  have v := value_multiply p _ _ hp left.andE₁ right.andE₁
  have a := value_multiply p _ _ hp hx hu
  have b := value_multiply p _ _ hp hy hu
  have c := value_multiply p _ _ hp hx hy
  have d := value_power p u two hp hu
  have e := value_multiply p _ _ hp c.andE₁ d.andE₁
  refine .andI v.andE₁ (.andI c.andE₁ (.andI hu ?_))
  ipra_zle zsl left.andE₂.andE₂ + zsl right.andE₂.andE₂ with ZT.toZ_eq e.andE₂ +
    ZT.toZ_eq c.andE₂ + ZT.toZ_eq d.andE₂ - ZT.toZ_eq a.andE₂ - ZT.toZ_eq b.andE₂ -
    ZT.toZ_eq v.andE₂

#print axioms valuation
#print axioms of_average
#print axioms of_factor
#print axioms pair

end LeanProofs.IPRA.Analysis.RationalFactoredTest
