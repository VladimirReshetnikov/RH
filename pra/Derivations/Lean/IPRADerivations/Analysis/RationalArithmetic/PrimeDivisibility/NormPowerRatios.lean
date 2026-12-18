import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.SignedPowers
import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.UnitRatios
import IPRADerivations.Core.IntCancel

/-! # Ratios of proportional squared norms at a prime

Suppose two squared norms are a common constant times a square, up to
a signed power of a natural number prime to the chosen prime. Subtract
their valuations to cancel the constant. For norms themselves, cancel
the common factor of two in the valuation group.
-/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 15000

namespace LeanProofs.IPRA.Analysis.RationalProductValues

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open GaussianRationalSyntheticBounds (natCode)
open RationalArgmin (rationalEq)
open RationalArithmetic (multiply)
open RationalDivision (divide)
open RationalPrimeValuation (nonzero value signedPower value_signedPower_unit value_power
  value_multiply congr_value)
open RationalPrimeValuationOrder (value_divide)
open RationalScalarDeterminantGaussianEmbedding (product)
open RationalScalarPowerGaussianEmbedding (power)

variable {n : ℕ} {Γ : List (Fm PTm n)}
  {p a b c c' C Q X Y : PTm n}

private theorem value_square (hp : Γ ⊢[PRAAx] prime p)
    (hC : Γ ⊢[PRAAx] nonzero C) (hx : Γ ⊢[PRAAx] nonzero X)
    (e : Γ ⊢[PRAAx] rationalEq a (multiply C (power X two))) :
    Γ ⊢[PRAAx] nonzero a ⋏ ZT.eq (value p a) (value p C + ZT.ofNat two * value p X) := by
  have d := value_power _ _ two hp hx
  have m := value_multiply _ _ _ hp hC d.andE₁
  have t := congr_value _ _ _ hp m.andE₁ e
  refine .andI t.andE₁ ?_
  ipra_lc ZT.toZ_eq t.andE₂ + ZT.toZ_eq m.andE₂ + ZT.toZ_eq d.andE₂

theorem scaled_norm_ratio (k : ZT n) (hp : Γ ⊢[PRAAx] prime p)
    (hC : Γ ⊢[PRAAx] nonzero C) (hQ : Γ ⊢[PRAAx] le one Q) (nd : Γ ⊢[PRAAx] neg (dvd p Q))
    (hx : Γ ⊢[PRAAx] nonzero X) (hy : Γ ⊢[PRAAx] nonzero Y)
    (left : Γ ⊢[PRAAx] rationalEq a (multiply C (power X two)))
    (right : Γ ⊢[PRAAx] rationalEq b
      (multiply (multiply C (signedPower (natCode Q) k)) (power Y two))) :
    Γ ⊢[PRAAx] nonzero (divide a b) ⋏
      ZT.eq (value p (divide a b)) (ZT.ofNat two*value p (divide X Y)) := by
  have unit := value_signedPower_unit k hp hQ nd
  have factor := value_multiply _ _ _ hp hC unit.andE₁
  have l := value_square hp hC hx left
  have r := value_square hp factor.andE₁ hy right
  have t := value_divide _ _ _ hp l.andE₁ r.andE₁
  have v := value_divide _ _ _ hp hx hy
  refine .andI t.andE₁ ?_
  ipra_lc ZT.toZ_eq t.andE₂ + ZT.toZ_eq l.andE₂ - ZT.toZ_eq r.andE₂ -
    ZT.toZ_eq factor.andE₂ - ZT.toZ_eq unit.andE₂ - 𝔞 two*ZT.toZ_eq v.andE₂

theorem norm_ratio (k : ZT n) (hp : Γ ⊢[PRAAx] prime p)
    (hc : Γ ⊢[PRAAx] nonzero c) (hc' : Γ ⊢[PRAAx] nonzero c')
    (hC : Γ ⊢[PRAAx] nonzero C) (hQ : Γ ⊢[PRAAx] le one Q) (nd : Γ ⊢[PRAAx] neg (dvd p Q))
    (hx : Γ ⊢[PRAAx] nonzero X) (hy : Γ ⊢[PRAAx] nonzero Y)
    (left : Γ ⊢[PRAAx] rationalEq (power c two) (multiply C (power X two)))
    (right : Γ ⊢[PRAAx] rationalEq (power c' two)
      (multiply (multiply C (signedPower (natCode Q) k)) (power Y two))) :
    Γ ⊢[PRAAx] ZT.eq (value p (divide c c')) (value p (divide X Y)) := by
  have l := value_power _ _ two hp hc
  have r := value_power _ _ two hp hc'
  have e := (scaled_norm_ratio k hp hC hQ nd hx hy left right).andE₂
  have w := value_divide _ _ _ hp l.andE₁ r.andE₁
  have v := value_divide _ _ _ hp hc hc'
  apply zt_mul_eq_cancel_nat_left (d := two) (le_succ_self one)
  ipra_lc 𝔞 two*ZT.toZ_eq v.andE₂ - ZT.toZ_eq l.andE₂ + ZT.toZ_eq r.andE₂ -
    ZT.toZ_eq w.andE₂ + ZT.toZ_eq e

variable {f g h : PTm 2} {R : ZB} {N S x y u z : PTm n}

theorem value_norm_ratio (k : ZT n) (hp : Γ ⊢[PRAAx] prime p)
    (hc : Γ ⊢[PRAAx] nonzero c) (hc' : Γ ⊢[PRAAx] nonzero c')
    (hC : Γ ⊢[PRAAx] nonzero C) (hQ : Γ ⊢[PRAAx] le one Q) (nd : Γ ⊢[PRAAx] neg (dvd p Q))
    (hf : Γ ⊢[PRAAx] regular f N x) (hg : Γ ⊢[PRAAx] regular g N y)
    (left : Γ ⊢[PRAAx] rationalEq (power c two) (multiply C (power (product f N x) two)))
    (right : Γ ⊢[PRAAx] rationalEq (power c' two)
      (multiply (multiply C (signedPower (natCode Q) k)) (power (product g N y) two))) :
    Γ ⊢[PRAAx] ZT.eq (value p (divide c c')) (value p (divide (product f N x) (product g N y))) :=
  norm_ratio k hp hc hc' hC hQ nd (value_product hp hf).andE₁ (value_product hp hg).andE₁ left right

theorem charge_norm_ratio (k : ZT n) (hp : Γ ⊢[PRAAx] prime p)
    (hc : Γ ⊢[PRAAx] nonzero c) (hc' : Γ ⊢[PRAAx] nonzero c')
    (hC : Γ ⊢[PRAAx] nonzero C) (hQ : Γ ⊢[PRAAx] le one Q) (nd : Γ ⊢[PRAAx] neg (dvd p Q))
    (hf : Γ ⊢[PRAAx] regular f N x) (hg : Γ ⊢[PRAAx] regular g N y)
    (left : Γ ⊢[PRAAx] rationalEq (power c two) (multiply C (power (product f N x) two)))
    (right : Γ ⊢[PRAAx] rationalEq (power c' two)
      (multiply (multiply C (signedPower (natCode Q) k)) (power (product g N y) two)))
    (hh : Γ ⊢[PRAAx] regular h N u) (cost : Γ ⊢[PRAAx] charges f g h R p N S x y u z) :
    Γ ⊢[PRAAx] zle (-(ZT.ofNat S*value p (multiply (divide c c') (product h N u)))) (R.sum N z) := by
  have eq := value_norm_ratio k hp hc hc' hC hQ nd hf hg left right
  have ratio := value_divide _ _ _ hp (value_product hp hf).andE₁ (value_product hp hg).andE₁
  have v := value_multiply _ _ _ hp (value_divide _ _ _ hp hc hc').andE₁ (value_product hp hh).andE₁
  apply charge_of_values hp hf hg hh cost
  ipra_lc ZT.toZ_eq v.andE₂ + ZT.toZ_eq eq + ZT.toZ_eq ratio.andE₂

#print axioms scaled_norm_ratio
#print axioms value_norm_ratio
#print axioms charge_norm_ratio

end LeanProofs.IPRA.Analysis.RationalProductValues
