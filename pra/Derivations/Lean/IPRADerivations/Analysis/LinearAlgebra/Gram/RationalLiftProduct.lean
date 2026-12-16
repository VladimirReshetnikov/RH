import IPRADerivations.Analysis.RationalArithmetic.Representations.RationalAbsoluteProduct
import IPRADerivations.Analysis.RationalArithmetic.Representations.RationalJacobiScalar

/-! # Two volume factorizations in a squared determinant product -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph

open_ipra
open GaussianRationalL1 (scalarAbs)
open GaussianRationalSyntheticBounds (natCode)
open RationalAbsoluteProduct (abs_split)
open RationalAlgebra (multiply_associative multiply_congr)
open RationalArgmin (rationalEq)
open RationalArithmetic (multiply)
open RationalDivision (rationalEq_trans rationalEq_symm rationalEq_refl rationalEq_of_eq
  multiply_rationalEq_congr)
open private square_product from IPRADerivations.Analysis.RationalArithmetic.Representations.RationalJacobiScalar

variable {n : ℕ} {Γ : List (Fm PTm n)} {D H S J U C δ : PTm n}

theorem lift_product
    (gram : Γ ⊢[PRAAx] rationalEq D (multiply (multiply U U) H))
    (lift : Γ ⊢[PRAAx] rationalEq (scalarAbs S) (multiply (scalarAbs J) (scalarAbs U)))
    (chart : Γ ⊢[PRAAx] rationalEq (scalarAbs S) (multiply (natCode δ) (scalarAbs C))) :
    Γ ⊢[PRAAx] rationalEq (multiply (multiply (scalarAbs J) (scalarAbs J)) (scalarAbs D))
      (multiply (multiply (natCode δ) (natCode δ))
        (multiply (multiply (scalarAbs C) (scalarAbs C)) (scalarAbs H))) := by
  have fact := rationalEq_trans (rationalEq_symm lift) chart
  have square := (square_product (Γ := Γ) (scalarAbs J) (scalarAbs U)).eqSymm.eqTrans
    ((multiply_rationalEq_congr fact fact).eqTrans (square_product (natCode δ) (scalarAbs C)))
  apply rationalEq_of_eq
  exact (multiply_rationalEq_congr (rationalEq_refl _) (abs_split gram)).eqTrans
    ((multiply_associative _ _ _).eqSymm.eqTrans
      ((multiply_congr square (.eqRefl _)).eqTrans (multiply_associative _ _ _)))

#print axioms lift_product

end LeanProofs.IPRA.Analysis.RationalMetricGraph
