import IPRADerivations.Analysis.RationalArithmetic.FiniteProducts.FactorOperations.RationalProductLaws
import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.IntegralTail
import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.NaturalAgreement
import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.PairedOrders
import IPRADerivations.Analysis.RationalArithmetic.Representations.RationalRepresentationOrder

/-! # Powers of a product of paired orders

Taking the v-th power of j copies of the same order gives the natural
power with exponent jv. Its rational code is integral at every prime.
The two size hypotheses ensure that the order is nonzero. -/

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalProductValues

open_ipra
open LeanProofs.IPRA (inst1)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open GaussianRationalSyntheticBounds (natCode subst_natCode)
open RationalDeterminantPrimeIntegral (integral subst_integral)
open RationalDividedPowers (iterated power_natCode)
open RationalDivision (positive_nonzero)
open RationalFiniteProduct (product subst_product)
open RationalPrimeDivisibility (nat_integral)
open RationalPrimeValuation (nonzero nonzero_congr value value_nonnegative_of_integral)
open RationalProductLaws (constBody ratProd_const_code)
open RationalRepresentationOrder (positive_natCode_of_pos)
open RationalScalarPowerGaussianEmbedding (power powerF subst_power)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p q₁ q₂ : PTm n}

theorem natural_product_power (H j v : PTm n) :
    Γ ⊢[PRAAx] power (product (natCode (var 1)) j H) v ≐ natCode (pw H (j*v)) := by
  have e := ratProd_const_code (Γ := Γ) (natCode (var 0)) j H
  simp only [constBody,inst1,subst_natCode,Syn.subst_var,Matrix.cons_val_zero] at e
  exact (congrAp2 powerF (.eqRefl v) e).eqTrans ((iterated _ _ _).eqTrans (power_natCode _ _))

def orderPower (q₁ q₂ j v : PTm n) :=
  power (product (natCode (var 1)) j (pairedOrder q₁ q₂ (num 4))) v

ipra_subst orderPower [subst_power,subst_product,subst_pairedOrder,PTm.subst_num]

theorem order_power_code (q₁ q₂ j v : PTm n) :
    Γ ⊢[PRAAx] orderPower q₁ q₂ j v ≐ natCode (pw (pairedOrder q₁ q₂ (num 4)) (j*v)) :=
  natural_product_power (pairedOrder q₁ q₂ (num 4)) j v

theorem order_power_nonzero (j v : PTm n)
    (h₁ : Γ ⊢[PRAAx] le two q₁) (h₂ : Γ ⊢[PRAAx] le two q₂) :
    Γ ⊢[PRAAx] nonzero (orderPower q₁ q₂ j v) :=
  nonzero_congr (order_power_code q₁ q₂ j v).eqSymm
    (positive_nonzero (positive_natCode_of_pos (pw_one_le (paired_positive (num 4) h₁ h₂) (j*v))))

theorem order_power_integral (q₁ q₂ j v : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] integral p (orderPower q₁ q₂ j v) := by
  ipra_rw [order_power_code] using [subst_integral]
  exact nat_integral _ _ hp

theorem order_power_nonneg (q₁ q₂ j v : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] zle (ZT.ofNat zero) (value p (orderPower q₁ q₂ j v)) :=
  value_nonnegative_of_integral hp (order_power_integral q₁ q₂ j v hp)

#print axioms natural_product_power
#print axioms order_power_code
#print axioms order_power_nonzero
#print axioms order_power_integral
#print axioms order_power_nonneg

end LeanProofs.IPRA.Analysis.RationalProductValues
