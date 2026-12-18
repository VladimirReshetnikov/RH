import IPRADerivations.Analysis.Polynomials.Determinants.RationalEmbedding.RationalDiagonalVolume
import IPRADerivations.Analysis.RationalArithmetic.Powers.RationalDividedPowers
import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.PrescribedValuations
import IPRADerivations.Analysis.Polynomials.Products.RationalSignedWeights

/-! # Signed cost of two scalar changes on k columns

The common scale cancels exactly in the determinant product.
Each of the two column multipliers may have signed prime valuations.
The initial volume factor reads both sets of valuations with
multiplicity k, without clipping either one at zero. -/

set_option autoImplicit false
set_option maxHeartbeats 370000

namespace LeanProofs.IPRA.Analysis.RationalPolynomialDiagonal

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.PhiLower (prime_two)
open RationalAlgebra (multiply_congr multiply_commutative)
open RationalArithmetic (multiply)
open RationalDividedPowers (distributed shuffle)
open RationalDivision (divide multiply_divide_cancel multiply_recode_left multiply_recode_right)
open RationalPrimeValuation (nonzero value value_power prescribed prescribed_at prescribed_outside
  prescribed_nonzero)
open RationalScalarPowerGaussianEmbedding (power powerF)
open RationalWeightedLocal (product_value)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p c x y : PTm n}
variable {s t : ZT n}

theorem amount_cancel (x y k : PTm n) (hc : Γ ⊢[PRAAx] nonzero c) :
    Γ ⊢[PRAAx] multiply (amount c c k) (amount (divide x c) (divide y c) k) ≐ amount x y k := by
  have e : Γ ⊢[PRAAx] multiply (multiply c c) (multiply (divide x c) (divide y c)) ≐
      multiply x y := by
    refine (shuffle _ _ _ _).eqTrans ?_
    have f (z : PTm n) := (multiply_commutative c (divide z c)).eqTrans (multiply_divide_cancel z c hc)
    exact (multiply_congr (f x) (f y)).eqTrans
      ((multiply_recode_left _ _).eqTrans (multiply_recode_right _ _))
  exact (multiply_congr (distributed _ _ _).eqSymm (distributed _ _ _).eqSymm).eqTrans
    ((distributed _ _ _).eqSymm.eqTrans ((congrAp2 powerF (.eqRefl k) e).eqTrans (distributed _ _ _)))

theorem amount_value (k : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hx : Γ ⊢[PRAAx] nonzero x ⋏ ZT.eq (value p x) s)
    (hy : Γ ⊢[PRAAx] nonzero y ⋏ ZT.eq (value p y) t) :
    Γ ⊢[PRAAx] nonzero (amount x y k) ⋏ ZT.eq (value p (amount x y k)) (ZT.ofNat k * (s+t)) := by
  have h := product_value hp (value_power p _ k hp hx.andE₁) (value_power p _ k hp hy.andE₁)
  refine .andI h.andE₁ (ZT.derive ?_)
  unfold amount
  simp only [ZT.toZ_eq h.andE₂,ZT.toZ_add,ZT.toZ_mul,ZT.toZ_eq hx.andE₂,ZT.toZ_eq hy.andE₂]
  ring

theorem amount_nonzero (k : PTm n) (hx : Γ ⊢[PRAAx] nonzero x) (hy : Γ ⊢[PRAAx] nonzero y) :
    Γ ⊢[PRAAx] nonzero (amount x y k) :=
  (amount_value k prime_two (.andI hx (ZT.derive rfl)) (.andI hy (ZT.derive rfl))).andE₁

variable (f g : ZT 2) (u N k : PTm n)

theorem amount_prescribed (hp : Γ ⊢[PRAAx] prime p) (hi : Γ ⊢[PRAAx] lt p N) :
    Γ ⊢[PRAAx] ZT.eq (value p (amount (prescribed f u N) (prescribed g u N) k))
      (ZT.ofNat k * (f.subst ![p,u] + g.subst ![p,u])) :=
  (amount_value k hp (.andI (prescribed_nonzero _ _ _) (prescribed_at _ _ _ hp hi))
    (.andI (prescribed_nonzero _ _ _) (prescribed_at _ _ _ hp hi))).andE₂

theorem amount_outside (hp : Γ ⊢[PRAAx] prime p) (hi : Γ ⊢[PRAAx] le N p) :
    Γ ⊢[PRAAx] ZT.eq (value p (amount (prescribed f u N) (prescribed g u N) k)) (ZT.ofNat zero) := by
  have e := amount_value k hp (.andI (prescribed_nonzero f _ _) (prescribed_outside f u N hp hi))
    (.andI (prescribed_nonzero g _ _) (prescribed_outside g u N hp hi))
  apply ZT.derive
  simp only [ZT.toZ_eq e.andE₂,ZT.toZ_mul,ZT.toZ_add,ZT.toZ_ofNat,Q.mk_zero,map_zero]
  ring

#print axioms amount_cancel
#print axioms amount_value
#print axioms amount_nonzero
#print axioms amount_prescribed
#print axioms amount_outside

end LeanProofs.IPRA.Analysis.RationalPolynomialDiagonal
