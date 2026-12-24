import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalColumnHeight
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalImageTransport
import IPRADerivations.Analysis.RationalArithmetic.Representations.RationalRepresentationOrder

/-! # Exact scaling of the height of an integral column

Compare absolute numerators before taking the maximum. Bounding
every scaled entry also bounds the scaled maximum, including at
scale zero and in dimension zero. -/

set_option autoImplicit false
set_option maxRecDepth 9600

namespace LeanProofs.IPRA.Analysis.RationalColumnHeight

open_ipra
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open RationalColumnBudget (scalar subst_scalar)
open RationalIntegralBlocks (integerRect subst_integerRect integer_at)
open LeanProofs.IPRA.Foundations.GapDecision (zabs_ofNat)
open RationalDivision (rationalEq_of_eq)
open RationalImageTransport (integer_scale)
open RationalMatrixScaling (scaleMat scaleMat_at subst_scaleMat)
open RationalRepresentationOrder (represents_numerator_of_denominator_one zabs_mul_of_rationalEq)
open RationalSignedInteger (natCode natCode_represents subst_natCode)

variable {n : ℕ} {Γ : List (Fm PTm n)} {X Y d i H : PTm n}

theorem scale_at (q : PTm n) (ix : Γ ⊢[PRAAx] integerRect X d one)
    (hi : Γ ⊢[PRAAx] lt i d) :
    Γ ⊢[PRAAx] scalar (cell (scaleMat (natCode q) X d one) i zero) ≐
      q * scalar (cell X i zero) := by
  have hx := represents_numerator_of_denominator_one (integer_at ix hi (le_refl one))
  have hr := represents_numerator_of_denominator_one (integer_at (integer_scale q ix) hi (le_refl one))
  exact (zabs_mul_of_rationalEq (natCode_represents q) hx
    (rationalEq_of_eq (scaleMat_at _ _ _ _ _ _ hi (le_refl one))) hr).eqSymm.eqTrans
      (congrMul (zabs_ofNat q) (.eqRefl _))

theorem height_scale (q : PTm n) (ix : Γ ⊢[PRAAx] integerRect X d one) :
    Γ ⊢[PRAAx] height (scaleMat (natCode q) X d one) d ≐ q * height X d := by
  refine le_antisymm (height_le ?_) (mul_height_le q ?_)
  · ipra_enter [hi] with [ix] using [subst_scalar,subst_cell,subst_scaleMat,subst_natCode,
      subst_integerRect,subst_height]
    exact le_congr (scale_at _ ix hi).eqSymm (.eqRefl _) (mul_le_mul_left _ (cell_le _ hi))
  · ipra_enter [hi] with [ix] using [subst_scalar,subst_cell,subst_scaleMat,subst_natCode,
      subst_integerRect,subst_height]
    exact le_congr (scale_at _ ix hi) (.eqRefl _) (cell_le _ hi)

#print axioms scale_at
#print axioms height_scale

end LeanProofs.IPRA.Analysis.RationalColumnHeight
