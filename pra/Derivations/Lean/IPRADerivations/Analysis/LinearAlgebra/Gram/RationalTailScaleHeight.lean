import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTailScaleCells
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalColumnHeightScale

/-! # Reading the heights of scaled columns -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2100000

namespace LeanProofs.IPRA.Analysis.RationalTailScale

open_ipra
open GaussianPolynomialDeterminantTerms (cell)
open LeanProofs.IPRA.Foundations.GapDecision (zabs_ofNat)
open RationalArgmin (rationalEq)
open RationalArithmetic (multiply)
open RationalColumnBudget (scalar)
open RationalColumnHeight (height cell_le)
open RationalDivision (rationalEq_trans rationalEq_symm rationalEq_multiply_one_left)
open RationalIntegralBlocks (integerRect integer_at integer_mul)
open RationalMatrixAlgebra (matMul matMul_assoc matEq_at)
open RationalRepresentationOrder (represents_numerator_of_denominator_one zabs_mul_of_rationalEq)
open RationalSignedInteger (natCode natCode_represents)

variable {n : ℕ} {Γ : List (Fm PTm n)} {G v a b i j : PTm n}

private theorem scaled_le (s t : PTm n) (ig : Γ ⊢[PRAAx] integerRect G (a+b) (a+b))
    (iv : Γ ⊢[PRAAx] integerRect v (a+b) one) (hi : Γ ⊢[PRAAx] lt i (a+b))
    (eq : Γ ⊢[PRAAx] rationalEq
      (cell (matMul (scale a b s) (matMul G v (a+b) (a+b) one) (a+b) (a+b) one) i zero)
      (multiply (natCode t) (cell (matMul G v (a+b) (a+b) one) i zero))) :
    Γ ⊢[PRAAx] le (t * scalar (cell (matMul G v (a+b) (a+b) one) i zero))
      (height (matMul (matrix G a b s) v (a+b) (a+b) one) (a+b)) := by
  have step := matEq_at (matMul_assoc (scale a b s) G v (a+b) (a+b) (a+b) one) hi (le_refl one)
  have hx := represents_numerator_of_denominator_one (integer_at (integer_mul ig iv) hi (le_refl one))
  have hr := represents_numerator_of_denominator_one
    (integer_at (integer_mul (integer_matrix s ig) iv) hi (le_refl one))
  have e := zabs_mul_of_rationalEq (natCode_represents t) hx (rationalEq_trans step eq) hr
  exact le_congr (e.eqSymm.eqTrans (congrMul (zabs_ofNat t) (.eqRefl _))) (.eqRefl _)
    (cell_le _ hi)

theorem head_le (s : PTm n) (ig : Γ ⊢[PRAAx] integerRect G (a+b) (a+b))
    (iv : Γ ⊢[PRAAx] integerRect v (a+b) one) (hi : Γ ⊢[PRAAx] lt i a) :
    Γ ⊢[PRAAx] le (scalar (cell (matMul G v (a+b) (a+b) one) i zero))
      (height (matMul (matrix G a b s) v (a+b) (a+b) one) (a+b)) := by
  refine le_congr (one_mul _) (.eqRefl _) (scaled_le s one ig iv (Order.lt_add_right b hi) ?_)
  exact rationalEq_trans (scale_head _ b s hi) (rationalEq_symm (rationalEq_multiply_one_left _))

theorem tail_le (s : PTm n) (ig : Γ ⊢[PRAAx] integerRect G (a+b) (a+b))
    (iv : Γ ⊢[PRAAx] integerRect v (a+b) one) (hj : Γ ⊢[PRAAx] lt j b) :
    Γ ⊢[PRAAx] le (s * scalar (cell (matMul G v (a+b) (a+b) one) (a+j) zero))
      (height (matMul (matrix G a b s) v (a+b) (a+b) one) (a+b)) :=
  scaled_le s s ig iv (Order.add_lt_add_left a hj) (scale_tail _ a s hj)

#print axioms head_le
#print axioms tail_le

end LeanProofs.IPRA.Analysis.RationalTailScale
