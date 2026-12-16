import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalLatticeRectDigits

/-! # Compute the integral quotient of matrices with equal residue keys -/

set_option autoImplicit false
set_option maxHeartbeats 820000
set_option maxRecDepth 11000

namespace LeanProofs.IPRA.Analysis.RationalLatticeBox

open_ipra
open LeanProofs.IPRA.Foundations.ConstantRadixPacking (packed packed_lt packed_digit)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalSyntheticBounds (natCode subst_natCode)
open RationalIntegralBlocks (integerRect subst_integerRect integer_at)
open RationalLocalInversion (scaleMat scaleMat_at subst_scaleMat)
open RationalMatrixAlgebra (matEq matEq_at subst_matEq)
open RationalMatrixTraceAndProjectors (matSub matSub_at subst_matSub)

variable {n : ℕ} {Γ : List (Fm PTm n)} {X Y Z M q t i j : PTm n}


open RationalArgmin (subst_rationalEq)
open RationalDivision (rationalEq_of_eq)
open RationalMatrixAlgebra (matEqRow)

theorem rectKey_quotient (hm : Γ ⊢[PRAAx] le one M)
    (ix : Γ ⊢[PRAAx] integerRect X q t) (iy : Γ ⊢[PRAAx] integerRect Y q t)
    (eq : Γ ⊢[PRAAx] rectKey X q t M ≐ rectKey Y q t M) :
    Γ ⊢[PRAAx] integerRect (rectQuotient M X Y q t) q t ⋏
      matEq (matSub X Y q t) (scaleMat (natCode M) (rectQuotient M X Y q t) q t) q t := by
  refine .andI (rectQuotient_integer _ _ _ _ _) ?_
  unfold matEq matEqRow
  ipra_enter [hi,hj] with [hm,ix,iy,eq] using [subst_rectKey,subst_integerRect,subst_cell,
    subst_rationalEq,subst_scaleMat,subst_natCode,subst_matSub,subst_rectQuotient]
  have diff := digit_difference hm (integer_at ix hi hj) (integer_at iy hi hj)
    (rectKey_entry hm eq hi hj)
  exact rationalEq_of_eq ((matSub_at _ _ _ _ _ _ hi hj).eqTrans
    (diff.eqTrans ((scaleMat_at _ _ _ _ _ _ hi hj).eqTrans
      (RationalAlgebra.multiply_congr (.eqRefl _) (rectQuotient_at _ _ _ _ _ _ _ hi hj))).eqSymm))

#print axioms rectKey_quotient

end LeanProofs.IPRA.Analysis.RationalLatticeBox
