import IPRADerivations.Analysis.RationalArithmetic.Powers.RationalDividedPowers
import IPRADerivations.Analysis.RationalArithmetic.RationalDivision

/-! # Powers of equal rational numbers have identical codes -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalDividedPowers

open_ipra
open RationalAlgebra (multiply_congr)
open RationalArgmin (rationalEq subst_rationalEq)
open RationalDivision (multiply_rationalEq_congr rationalEq_of_eq)
open RationalGaussianEmbedding (scalarOne subst_scalarOne)
open RationalScalarPowerGaussianEmbedding (power power_zero power_succ subst_power)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem scalar_one_power (k : PTm n) : Γ ⊢[PRAAx] power scalarOne k ≐ scalarOne := by
  ipra_induct k using [subst_power,subst_scalarOne]
  · exact power_zero _
  · ipra_step [ih] using [subst_power,subst_scalarOne]
    exact (power_succ _ _).eqTrans ((multiply_congr ih (.eqRefl _)).eqTrans one_squared)

theorem power_rationalEq_congr {x y : PTm n} (k : PTm n) (h : Γ ⊢[PRAAx] rationalEq x y) :
    Γ ⊢[PRAAx] power x k ≐ power y k := by
  ipra_induct k using [subst_power]
  · exact (power_zero x).eqTrans (power_zero y).eqSymm
  · ipra_step [ih] with [h] using [subst_power,subst_rationalEq]
    exact (power_succ _ _).eqTrans ((multiply_rationalEq_congr (rationalEq_of_eq ih) h).eqTrans
      (power_succ _ _).eqSymm)

#print axioms scalar_one_power
#print axioms power_rationalEq_congr

end LeanProofs.IPRA.Analysis.RationalDividedPowers
