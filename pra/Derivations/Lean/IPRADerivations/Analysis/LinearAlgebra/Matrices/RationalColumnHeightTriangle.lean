import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalColumnHeight
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixExpressions
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIntegralProduct
import IPRADerivations.Analysis.RationalArithmetic.Representations.RationalRepresentationOrder

/-! # Height under addition, negation and subtraction

On integral columns negation preserves the absolute numerator of
each entry. Addition costs at most the sum of the two maxima. -/

set_option autoImplicit false
set_option maxRecDepth 9600

namespace LeanProofs.IPRA.Analysis.RationalColumnHeight

open_ipra
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open RationalColumnBudget (scalar subst_scalar)
open RationalIntegralBlocks (integerRect subst_integerRect integer_at)
open LeanProofs.IPRA.IntOrder (zabs_congr zabs_neg zabs_tri)
open RationalArithmetic (represents)
open RationalBlockTriangular (matAdd matAdd_at matNeg matNeg_at subst_matAdd subst_matNeg)
open RationalDivision (rationalEq_of_eq)
open RationalIntegralBlocks (integer_add integer_neg)
open RationalMatrixTraceAndProjectors (matSub)
open RationalRepresentationOrder (represents_numerator_of_denominator_one zt_eq_of_rationalEq_repr)
open RationalRepresentations (represents_negative scalar_add_same)
open RationalSupMetric (numeratorOf denominatorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)} {X Y d i H : PTm n}

private theorem read_value {a b : PTm n} {u : ZT n} (ha : Γ ⊢[PRAAx] denominatorOf a ≐ one)
    (hb : Γ ⊢[PRAAx] represents b u one) (e : Γ ⊢[PRAAx] a ≐ b) :
    ZT.toZ Γ (numeratorOf a) = ZT.toZ Γ u := by
  have h := ZT.toZ_eq (zt_eq_of_rationalEq_repr
    (represents_numerator_of_denominator_one ha) hb (rationalEq_of_eq e))
  simpa only [ZT.toZ_mul,ZT.toZ_ofNat,Q.mk_one,map_one,_root_.one_mul] using h

theorem add_le_at (ix : Γ ⊢[PRAAx] integerRect X d one) (iy : Γ ⊢[PRAAx] integerRect Y d one)
    (hi : Γ ⊢[PRAAx] lt i d) :
    Γ ⊢[PRAAx] le (scalar (cell (matAdd X Y d one) i zero))
      (scalar (cell X i zero) + scalar (cell Y i zero)) := by
  have hx := represents_numerator_of_denominator_one (integer_at ix hi (le_refl one))
  have hy := represents_numerator_of_denominator_one (integer_at iy hi (le_refl one))
  have e := read_value (integer_at (integer_add ix iy) hi (le_refl one))
    (scalar_add_same _ _ _ _ one (le_refl one) hx hy) (matAdd_at _ _ _ _ _ _ hi (le_refl one))
  exact zabs_tri (e.trans (ZT.toZ_add _ _))

theorem height_add (ix : Γ ⊢[PRAAx] integerRect X d one) (iy : Γ ⊢[PRAAx] integerRect Y d one) :
    Γ ⊢[PRAAx] le (height (matAdd X Y d one) d) (height X d + height Y d) := by
  apply height_le
  ipra_enter [hi] with [ix,iy] using [subst_scalar,subst_cell,subst_matAdd,subst_integerRect,subst_height]
  exact le_trans (add_le_at ix iy hi) (add_le_add₂ (cell_le _ hi) (cell_le _ hi))

theorem neg_at (ix : Γ ⊢[PRAAx] integerRect X d one) (hi : Γ ⊢[PRAAx] lt i d) :
    Γ ⊢[PRAAx] scalar (cell (matNeg X d one) i zero) ≐ scalar (cell X i zero) := by
  have hx := represents_numerator_of_denominator_one (integer_at ix hi (le_refl one))
  have e := read_value (integer_at (integer_neg ix) hi (le_refl one))
    (represents_negative _ _ _ hx) (matNeg_at _ _ _ _ _ hi (le_refl one))
  exact (zabs_congr e).eqTrans (zabs_neg _)

theorem height_neg (ix : Γ ⊢[PRAAx] integerRect X d one) :
    Γ ⊢[PRAAx] height (matNeg X d one) d ≐ height X d := by
  refine le_antisymm (height_le ?_) (height_le ?_)
  · ipra_enter [hi] with [ix] using [subst_scalar,subst_cell,subst_matNeg,subst_integerRect,subst_height]
    exact le_congr (neg_at ix hi).eqSymm (.eqRefl _) (cell_le _ hi)
  · ipra_enter [hi] with [ix] using [subst_scalar,subst_cell,subst_matNeg,subst_integerRect,subst_height]
    exact le_congr (neg_at ix hi) (.eqRefl _) (cell_le _ hi)

theorem height_sub (ix : Γ ⊢[PRAAx] integerRect X d one) (iy : Γ ⊢[PRAAx] integerRect Y d one) :
    Γ ⊢[PRAAx] le (height (matSub X Y d one) d) (height X d + height Y d) :=
  le_congr (.eqRefl _) (congrAdd (.eqRefl _) (height_neg iy)) (height_add ix (integer_neg iy))

#print axioms add_le_at
#print axioms height_add
#print axioms neg_at
#print axioms height_neg
#print axioms height_sub

end LeanProofs.IPRA.Analysis.RationalColumnHeight
