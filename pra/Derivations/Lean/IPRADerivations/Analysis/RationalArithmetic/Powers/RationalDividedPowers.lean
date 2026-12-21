import IPRADerivations.Analysis.RationalArithmetic.Powers.RationalScalarPowerGaussianEmbedding
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.NaturalProducts
import IPRADerivations.Core.InductTactics
import IPRADerivations.Core.RewriteTactics
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalSumConstants

/-! Rational power laws and rescaling of divided powers. The equalities are on codes
even if a matrix entry is not itself a canonical rational. -/

set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 7800

namespace LeanProofs.IPRA.Analysis.RationalDividedPowers

open_ipra
open GaussianRationalSyntheticBounds (natCode subst_natCode natCode_multiply natCode_congr)
open RationalArithmetic (multiply subst_multiply)
open RationalAlgebra (multiply_congr multiply_associative)
open RationalIntegerNormalization (normalize subst_normalize)
open Products (fact)
open RationalScalarPowerGaussianEmbedding (power power_zero power_succ power_canonical subst_power)
open RationalSumConstants (multiply_one_right)
open RationalGaussianEmbedding (scalarOne)
open RationalNormalForm (normalize_well_formed)

variable {n : ℕ} {Γ : List (Fm PTm n)}

alias shuffle := RationalNaturalProducts.multiply_shuffle

def dividedPower (c e : PTm n) := multiply (power c e) (normalize (ZT.ofNat one) (fact e))
ipra_subst dividedPower [fact]

theorem one_squared : Γ ⊢[PRAAx] multiply (scalarOne : PTm n) scalarOne ≐ scalarOne :=
  multiply_one_right _ (normalize_well_formed _ _ (le_refl one))

theorem power_natCode (M m : PTm n) :
    Γ ⊢[PRAAx] power (natCode M) m ≐ natCode (pw M m) := by
  ipra_induct m using [subst_power, subst_natCode]
  · exact (power_zero _).eqTrans (natCode_congr (pw_zero _).eqSymm)
  · ipra_step [ih] using [subst_power, subst_natCode]
    exact (power_succ _ _).eqTrans ((multiply_congr ih (.eqRefl _)).eqTrans
      ((natCode_multiply _ _).eqTrans (natCode_congr (pw_succ _ _).eqSymm)))

theorem joined (x i j : PTm n) :
    Γ ⊢[PRAAx] power x (i+j) ≐ multiply (power x i) (power x j) := by
  ipra_induct_upto j using [subst_power,subst_multiply]
  · ipra_rw [add_zero,power_zero x] using [subst_power,subst_multiply]
    exact (multiply_one_right _ (power_canonical _ _)).eqSymm
  · ipra_step [ih,_hi] using [subst_power,subst_multiply]
    ipra_rw [add_succ,power_succ,power_succ,ih] using [subst_power,subst_multiply]
    exact multiply_associative _ _ _

theorem iterated (x i j : PTm n) :
    Γ ⊢[PRAAx] power (power x i) j ≐ power x (i*j) := by
  ipra_induct_upto j using [subst_power]
  · ipra_rw [mul_zero,power_zero,power_zero] using [subst_power]
  · ipra_step [ih,_hi] using [subst_power]
    ipra_rw [mul_succ,power_succ,ih] using [subst_power,subst_multiply]
    exact (joined _ _ _).eqSymm

theorem distributed (x y k : PTm n) :
    Γ ⊢[PRAAx] power (multiply x y) k ≐ multiply (power x k) (power y k) := by
  ipra_induct_upto k using [subst_power,subst_multiply]
  · ipra_rw [power_zero,power_zero,power_zero] using [subst_power,subst_multiply]
    exact one_squared.eqSymm
  · ipra_step [ih,_hi] using [subst_power,subst_multiply]
    ipra_rw [power_succ,power_succ,power_succ,ih] using [subst_power,subst_multiply]
    exact shuffle _ _ _ _

theorem divided_scale (x c i j : PTm n) :
    Γ ⊢[PRAAx] dividedPower (multiply (power c i) x) j ≐
      multiply (power c (i*j)) (dividedPower x j) :=
  (multiply_congr ((distributed _ _ _).eqTrans
    (multiply_congr (iterated _ _ _) (.eqRefl _))) (.eqRefl _)).eqTrans (multiply_associative _ _ _)

#print axioms shuffle
#print axioms joined
#print axioms iterated
#print axioms distributed
#print axioms divided_scale

end LeanProofs.IPRA.Analysis.RationalDividedPowers
