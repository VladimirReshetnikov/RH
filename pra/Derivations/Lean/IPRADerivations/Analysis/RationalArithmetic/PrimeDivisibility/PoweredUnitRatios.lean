import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.UnitRatios

/-! # Powered ratios of products with a local unit

Raise a quotient of products to a common power and multiply it by
a local unit. The individual correcting factors need only appear
through the same power of their product.
-/

set_option autoImplicit false
set_option maxHeartbeats 770000

namespace LeanProofs.IPRA.Analysis.RationalProductValues

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalArgmin (rationalEq)
open RationalArithmetic (multiply)
open RationalDivision (divide)
open RationalPrimeValuation (nonzero value value_power value_multiply congr_value)
open RationalPrimeValuationOrder (value_divide)
open RationalScalarDeterminantGaussianEmbedding (product)
open RationalScalarPowerGaussianEmbedding (power)

variable {n : ℕ} {Γ : List (Fm PTm n)} {f g h : PTm 2} {R : ZB}
  {p N S x y u z Q q : PTm n}

theorem charge_unit_power (d : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hf : Γ ⊢[PRAAx] regular f N x) (hg : Γ ⊢[PRAAx] regular g N y)
    (hh : Γ ⊢[PRAAx] regular h N u) (cost : Γ ⊢[PRAAx] charges f g h R p N S x y u z)
    (hq : Γ ⊢[PRAAx] nonzero q) (uq : Γ ⊢[PRAAx] ZT.eq (value p q) (ZT.ofNat zero))
    (eq : Γ ⊢[PRAAx] rationalEq Q
      (multiply q (power (divide (product f N x) (product g N y)) d))) :
    Γ ⊢[PRAAx] zle (-(ZT.ofNat S*value p Q)) (ZT.ofNat d*R.sum N z +
      ZT.ofNat S*value p (power (product h N u) d)) := by
  have a := value_product hp hf
  have b := value_product hp hg
  have c := value_product hp hh
  have t := value_divide _ _ _ hp a.andE₁ b.andE₁
  have r := value_power _ _ d hp t.andE₁
  have w := value_multiply _ _ _ hp hq r.andE₁
  have e := congr_value _ _ _ hp w.andE₁ eq
  have v := value_power _ _ d hp c.andE₁
  have price := weighted_ratios hp hf hg hh cost
  ipra_zle 𝔞 d*zsl price with 𝔞 S*(ZT.toZ_eq e.andE₂ + ZT.toZ_eq w.andE₂ +
    ZT.toZ_eq uq + ZT.toZ_eq r.andE₂ + ZT.toZ_eq v.andE₂ + 𝔞 d*(ZT.toZ_eq t.andE₂ +
      ZT.toZ_eq a.andE₂ - ZT.toZ_eq b.andE₂ + ZT.toZ_eq c.andE₂ -
      ZT.toZ_eq (total_quotients hp hf hg)))

#print axioms charge_unit_power

end LeanProofs.IPRA.Analysis.RationalProductValues
