import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.WeightedRatios
import IPRADerivations.Core.LinearCombination

/-! # Prime charges of products with unit normalizations

Sum the individual signed charges and cancel the normalizing factors
of valuation zero. The valuation of a single compensating product can
then be used in a global comparison.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 14000

namespace LeanProofs.IPRA.Analysis.RationalProductValues

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalArgmin (rationalEq)
open RationalArithmetic (multiply)
open RationalDivision (divide rationalEq_refl)
open RationalPrimeValuation (nonzero value value_power value_multiply congr_value)
open RationalPrimeValuationOrder (value_divide)
open RationalScalarDeterminantGaussianEmbedding (product)
open RationalScalarPowerGaussianEmbedding (power)

variable {n : ℕ} {Γ : List (Fm PTm n)} {f g h : PTm 2} {R : ZB}
  {p N S x y u z Q q q' c c' h₀ : PTm n}

theorem charge_of_values (hp : Γ ⊢[PRAAx] prime p)
    (hf : Γ ⊢[PRAAx] regular f N x) (hg : Γ ⊢[PRAAx] regular g N y)
    (hh : Γ ⊢[PRAAx] regular h N u) (cost : Γ ⊢[PRAAx] charges f g h R p N S x y u z)
    (eq : Γ ⊢[PRAAx] ZT.eq (value p Q)
      (value p (product f N x) - value p (product g N y) + value p (product h N u))) :
    Γ ⊢[PRAAx] zle (-(ZT.ofNat S*value p Q)) (R.sum N z) := by
  have paid := weighted_ratios hp hf hg hh cost
  ipra_zle zsl paid with 𝔞 S*(ZT.toZ_eq eq +
    ZT.toZ_eq (value_product hp hf).andE₂ - ZT.toZ_eq (value_product hp hg).andE₂ +
    ZT.toZ_eq (value_product hp hh).andE₂ - ZT.toZ_eq (total_quotients hp hf hg))

theorem value_unit_denominator (k : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hx : Γ ⊢[PRAAx] nonzero x) (hq : Γ ⊢[PRAAx] nonzero q)
    (uq : Γ ⊢[PRAAx] ZT.eq (value p q) (ZT.ofNat zero))
    (ec : Γ ⊢[PRAAx] rationalEq c (divide x (power q k))) :
    Γ ⊢[PRAAx] nonzero c ⋏ ZT.eq (value p c) (value p x) := by
  have a := value_power p q k hp hq
  have b := value_divide _ _ _ hp hx a.andE₁
  have d := congr_value _ _ _ hp b.andE₁ ec
  refine .andI d.andE₁ ?_
  ipra_lc ZT.toZ_eq d.andE₂ + ZT.toZ_eq b.andE₂ - ZT.toZ_eq a.andE₂ - 𝔞 k*ZT.toZ_eq uq

theorem charge_of_units_eq (k : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hf : Γ ⊢[PRAAx] regular f N x) (hg : Γ ⊢[PRAAx] regular g N y)
    (hh : Γ ⊢[PRAAx] regular h N u) (cost : Γ ⊢[PRAAx] charges f g h R p N S x y u z)
    (hq : Γ ⊢[PRAAx] nonzero q) (hq' : Γ ⊢[PRAAx] nonzero q')
    (uq : Γ ⊢[PRAAx] ZT.eq (value p q) (ZT.ofNat zero))
    (uq' : Γ ⊢[PRAAx] ZT.eq (value p q') (ZT.ofNat zero))
    (ec : Γ ⊢[PRAAx] rationalEq c (divide (product f N x) (power q k)))
    (ec' : Γ ⊢[PRAAx] rationalEq c' (divide (product g N y) (power q' k)))
    (eh : Γ ⊢[PRAAx] rationalEq h₀ (product h N u)) :
    Γ ⊢[PRAAx] zle (-(ZT.ofNat S*value p (multiply (divide c c') h₀))) (R.sum N z) := by
  have a := value_unit_denominator k hp (value_product hp hf).andE₁ hq uq ec
  have b := value_unit_denominator k hp (value_product hp hg).andE₁ hq' uq' ec'
  have d := congr_value _ _ _ hp (value_product hp hh).andE₁ eh
  have r := value_divide _ _ _ hp a.andE₁ b.andE₁
  have v := value_multiply _ _ _ hp r.andE₁ d.andE₁
  apply charge_of_values hp hf hg hh cost
  ipra_lc ZT.toZ_eq v.andE₂ + ZT.toZ_eq r.andE₂ + ZT.toZ_eq a.andE₂ - ZT.toZ_eq b.andE₂ +
    ZT.toZ_eq d.andE₂

theorem charge_of_units (k : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hf : Γ ⊢[PRAAx] regular f N x) (hg : Γ ⊢[PRAAx] regular g N y)
    (hh : Γ ⊢[PRAAx] regular h N u) (cost : Γ ⊢[PRAAx] charges f g h R p N S x y u z)
    (hq : Γ ⊢[PRAAx] nonzero q) (hq' : Γ ⊢[PRAAx] nonzero q')
    (uq : Γ ⊢[PRAAx] ZT.eq (value p q) (ZT.ofNat zero))
    (uq' : Γ ⊢[PRAAx] ZT.eq (value p q') (ZT.ofNat zero)) :
    Γ ⊢[PRAAx] zle (-(ZT.ofNat S*value p (multiply
      (divide (divide (product f N x) (power q k)) (divide (product g N y) (power q' k)))
      (product h N u)))) (R.sum N z) :=
  charge_of_units_eq k hp hf hg hh cost hq hq' uq uq'
    (rationalEq_refl _) (rationalEq_refl _) (rationalEq_refl _)

#print axioms charge_of_values
#print axioms charge_of_units_eq
#print axioms charge_of_units

end LeanProofs.IPRA.Analysis.RationalProductValues
