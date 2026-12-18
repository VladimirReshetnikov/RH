import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.ClearedNormProducts
import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.NonzeroPower
import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.IntegralTail

/-! # A one-sided comparison of cleared norm products

Integrality of the product suffices. Any positive valuation gives
slack in the comparison. The exponent on the reference factor can
vanish, and no inverse modulo a prime is required. -/

set_option autoImplicit false
set_option maxHeartbeats 780000

namespace LeanProofs.IPRA.Analysis.RationalProductValues

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open PolynomialBisection (zle_scale_cancel)
open RationalArithmetic (multiply)
open RationalDeterminantPrimeIntegral (integral)
open RationalPrimeFactors (factors value_of_power)
open RationalPrimeValuation (value nonzero value_multiply value_nonnegative_of_integral)
open RationalScalarDeterminantGaussianEmbedding (product)
open RationalScalarPowerGaussianEmbedding (power)

variable {n : ℕ} {Γ : List (Fm PTm n)} {f : PTm 2} {b : ZB}
  {p d P N x y G h e : PTm n}

def integralComparison (f : PTm 2) (b : ZB) (p d P N x y G h e : PTm n) :=
  let R := multiply (power G (d*h)) (power (product f N x) e)
  le one d ⋏ le one e ⋏ nonzero R ⋏ integral p R ⋏ clearedValues f b p d P N x y

theorem of_integral_comparison (hp : Γ ⊢[PRAAx] prime p)
    (test : Γ ⊢[PRAAx] integralComparison f b p d P N x y G h e) :
    Γ ⊢[PRAAx] zle (-(ZT.ofNat (h*P)*value p G)) (ZT.ofNat e*b.sum N y) := by
  dsimp only [integralComparison] at test
  ipra_rcases test as ⟨hd,he,nz,int,obs⟩
  have fac := factors _ _ nz
  have left := value_of_power _ _ _ hp fac.andE₁
  have right := value_of_power _ _ _ hp fac.andE₂
  have prod := value_product hp (regular_of_product (nonzero_of_power he fac.andE₂))
  have full := value_multiply _ _ _ hp fac.andE₁ fac.andE₂
  have nonneg := value_nonnegative_of_integral hp int
  have sum := cleared_sum obs
  apply zle_scale_cancel hd
  ipra_zle 𝔞 P*zsl nonneg with 𝔞 e*ZT.toZ_eq sum -
    𝔞 P*(ZT.toZ_eq full.andE₂ + ZT.toZ_eq left + ZT.toZ_eq right + 𝔞 e*ZT.toZ_eq prod.andE₂)

#print axioms of_integral_comparison

end LeanProofs.IPRA.Analysis.RationalProductValues
