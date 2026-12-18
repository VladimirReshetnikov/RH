import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalChainSquares
import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.WeightedProductRatio

/-! # Finite price of the scalar in the determinant exchange

The normalization q in each single-step volume need not be a local
unit. Its contribution to the scalar price is the number of steps
times the difference of the two valuations. -/

set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 14500

namespace LeanProofs.IPRA.Analysis.RationalChainVolume

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalArgmin (rationalEq)
open RationalArithmetic (multiply)
open RationalDivision (divide)
open RationalLiftChainExchange (triProd triangleRegular triProd_regular)
open RationalPrimeValuation (nonzero value value_power value_multiply)
open RationalPrimeValuationOrder (value_divide)
open RationalProductValues (regular charges signed_product_ratio value_product)
open RationalScalarDeterminantGaussianEmbedding (product)

variable {n : ℕ} {Γ : List (Fm PTm n)} {C C' : PTm 3} {f g h : PTm 2} {R : ZB}
  {m x y q q' N r t u z p S : PTm n}

theorem scalar_value (hp : Γ ⊢[PRAAx] prime p) (hc : Γ ⊢[PRAAx] triangleRegular C m x)
    (hq : Γ ⊢[PRAAx] nonzero q) :
    Γ ⊢[PRAAx] nonzero (scalar C q m x) ⋏ ZT.eq (value p (scalar C q m x))
      (value p (triProd C zero m x) - ZT.ofNat m*value p q) := by
  have v := value_power p q m hp hq
  have w := value_divide p _ _ hp (triProd_regular hc) v.andE₁
  refine .andI w.andE₁ ?_
  unfold scalar
  ipra_lc ZT.toZ_eq w.andE₂ - ZT.toZ_eq v.andE₂

theorem scalar_price (hp : Γ ⊢[PRAAx] prime p)
    (hc : Γ ⊢[PRAAx] triangleRegular C m x) (hc' : Γ ⊢[PRAAx] triangleRegular C' m y)
    (hq : Γ ⊢[PRAAx] nonzero q) (hq' : Γ ⊢[PRAAx] nonzero q')
    (e : Γ ⊢[PRAAx] rationalEq (triProd C zero m x) (product f N r))
    (e' : Γ ⊢[PRAAx] rationalEq (triProd C' zero m y) (product g N t))
    (hh : Γ ⊢[PRAAx] regular h N u)
    (cost : Γ ⊢[PRAAx] charges f g h R p N S r t u z) :
    let c := scalar C q m x
    let c' := scalar C' q' m y
    Γ ⊢[PRAAx] zle (-(ZT.ofNat S*value p (multiply (divide c c') (product h N u))))
      (R.sum N z + ZT.ofNat (S*m)*(value p q - value p q')) := by
  have a := scalar_value hp hc hq
  have b := scalar_value hp hc' hq'
  have left := triProd_regular hc
  have right := triProd_regular hc'
  have price := signed_product_ratio hp left right e e' hh cost
  have d := value_divide p _ _ hp left right
  have v := value_multiply p _ _ hp d.andE₁ price.andE₁
  have d' := value_divide p _ _ hp a.andE₁ b.andE₁
  have v' := value_multiply p _ _ hp d'.andE₁ price.andE₁
  ipra_zle zsl price.andE₂ with 𝔞 S*(ZT.toZ_eq v'.andE₂ + ZT.toZ_eq d'.andE₂ +
    ZT.toZ_eq a.andE₂ - ZT.toZ_eq b.andE₂ - ZT.toZ_eq v.andE₂ - ZT.toZ_eq d.andE₂)

#print axioms scalar_value
#print axioms scalar_price

end LeanProofs.IPRA.Analysis.RationalChainVolume
