import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalUnimodularGram

/-! # Absolute values of powers and integral multiples -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalBlockRank

open_ipra
open GaussianRationalL1 (scalarAbs subst_scalarAbs)
open GaussianRationalSyntheticBounds (natCode natCode_multiply natCode_congr subst_natCode)
open PairedDiscriminants (magnitude)
open RationalAbsoluteProduct (abs_congr abs_mul)
open RationalArgmin (rationalEq subst_rationalEq)
open RationalArithmetic (multiply)
open RationalBorderScale (abs_natCode)
open RationalDivision (rationalEq_trans rationalEq_symm rationalEq_of_eq rationalEq_multiply_congr)
open RationalOrthogonalBasis (natCode_inj)
open RationalScalarPowerGaussianEmbedding (power subst_power power_zero power_succ)
open RationalSupMetric (denominatorOf)
open private abs_integer from IPRADerivations.Analysis.LinearAlgebra.Gram.RationalUnimodularGram

variable {n : ℕ} {Γ : List (Fm PTm n)} {D d : PTm n}

theorem absolute_power (r : PTm n) (eq : Γ ⊢[PRAAx] rationalEq (scalarAbs D) (natCode d)) :
    Γ ⊢[PRAAx] rationalEq (scalarAbs (power D r)) (natCode (pw d r)) := by
  ipra_induct r using [subst_rationalEq,subst_scalarAbs,subst_power,subst_natCode]
  · exact rationalEq_trans (abs_congr (rationalEq_of_eq (power_zero D)))
      (rationalEq_trans (abs_natCode one) (rationalEq_of_eq (natCode_congr (pw_zero d).eqSymm)))
  · ipra_step [ih] with [eq] using [subst_rationalEq,subst_scalarAbs,subst_power,subst_natCode]
    refine rationalEq_trans (abs_congr (rationalEq_of_eq (power_succ _ _)))
      (rationalEq_trans (abs_mul _ _) ?_)
    exact rationalEq_trans (rationalEq_multiply_congr ih eq)
      (rationalEq_of_eq ((natCode_multiply _ _).eqTrans (natCode_congr (pw_succ _ _).eqSymm)))

theorem integral_multiple {X A r : PTm n}
    (prod : Γ ⊢[PRAAx] rationalEq X (multiply A (power D r)))
    (ia : Γ ⊢[PRAAx] denominatorOf A ≐ one) (ix : Γ ⊢[PRAAx] denominatorOf X ≐ one)
    (eq : Γ ⊢[PRAAx] rationalEq (scalarAbs D) (natCode d)) :
    Γ ⊢[PRAAx] magnitude X ≐ magnitude A * pw d r := by
  refine natCode_inj (rationalEq_trans (rationalEq_symm (abs_integer X ix))
    (rationalEq_trans (abs_congr prod) (rationalEq_trans (abs_mul _ _) ?_)))
  exact rationalEq_trans (rationalEq_multiply_congr (abs_integer A ia) (absolute_power r eq))
    (rationalEq_of_eq (natCode_multiply _ _))

#print axioms absolute_power
#print axioms integral_multiple

end LeanProofs.IPRA.Analysis.RationalBlockRank
