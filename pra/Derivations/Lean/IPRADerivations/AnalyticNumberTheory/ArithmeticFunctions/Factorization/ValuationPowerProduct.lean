import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.RationalScaleValuation

/-! # Size and prime valuations of a product of two powers

The two exponents weight both the dyadic size bounds and the exact
valuations. Either exponent can be zero. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.ValuationMul

open_ipra
open LeanProofs.IPRA.Analysis.RationalScaleValuation (val_power)
open Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (val)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem power_product_bound (A H u v a b T : PTm n)
    (hA : Γ ⊢[PRAAx] le one A) (hH : Γ ⊢[PRAAx] le one H)
    (ha : Γ ⊢[PRAAx] le A (pw two a)) (hb : Γ ⊢[PRAAx] le H (pw two b))
    (room : Γ ⊢[PRAAx] le (u*a+v*b) T) :
    Γ ⊢[PRAAx] le one (pw A u*pw H v) ⋏ le (pw A u*pw H v) (pw two T) := by
  refine .andI (Common.one_le_mul _ _ (pw_one_le hA u) (pw_one_le hH v)) ?_
  have cap := Common.mul_le_mul (pw_le_pw u ha) (pw_le_pw v hb)
  have eq := (congrMul (pw_pow (Γ := Γ) two a u) (pw_pow two b v)).eqTrans
    (pw_add two (a*u) (b*v)).eqSymm
  exact le_trans (le_congr (.eqRefl _) eq cap) (pw_le_pw_exp Common.one_le_two (by ipra_le sl room))

theorem scaled_power_product_bound (A H L k j c a b D : PTm n)
    (hA : Γ ⊢[PRAAx] le one A) (hH : Γ ⊢[PRAAx] le one H)
    (ha : Γ ⊢[PRAAx] le A (pw two a)) (hb : Γ ⊢[PRAAx] le H (pw two b))
    (hc : Γ ⊢[PRAAx] c ≐ j*k) (room : Γ ⊢[PRAAx] le (L*a+k*b) (k*D)) :
    Γ ⊢[PRAAx] le one (pw A (j*L)*pw H c) ⋏ le (pw A (j*L)*pw H c) (pw two (c*D)) := by
  refine power_product_bound _ _ _ _ _ _ _ hA hH ha hb ?_
  ipra_le 𝔞 j*sl room with 𝔞 D*natEq hc - 𝔞 b*natEq hc

theorem val_power_product (p A H u v : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hA : Γ ⊢[PRAAx] le one A) (hH : Γ ⊢[PRAAx] le one H) :
    Γ ⊢[PRAAx] val p (pw A u*pw H v) ≐ u*val p A+v*val p H :=
  (val_mul hp (Common.pos_of_one_le (pw_one_le hA u))
    (Common.pos_of_one_le (pw_one_le hH v))).eqTrans
      (congrAdd (val_power p A u hp hA) (val_power p H v hp hH))

#print axioms power_product_bound
#print axioms scaled_power_product_bound
#print axioms val_power_product

end LeanProofs.IPRA.AnalyticNumberTheory.ValuationMul
