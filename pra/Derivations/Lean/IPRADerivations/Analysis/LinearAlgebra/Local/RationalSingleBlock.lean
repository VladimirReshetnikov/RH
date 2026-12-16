import IPRADerivations.Analysis.LinearAlgebra.Local.RationalBlockTriangular
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLocalInversion
import IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalDeterminantPrimeIntegral
import IPRADerivations.Core.OrderTactics

/-! # One-by-one rational matrices

The scalar diagonal matrix stores its sole entry unchanged. In particular
an integer code retains denominator one. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalSingleBlock

open_ipra
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open RationalAlgebra (add_congr multiply_congr)
open RationalArgmin (rationalEq rationalEq_congr subst_rationalEq)
open RationalArithmetic (add multiply)
open RationalBlockTriangular (matAdd matAdd_at zeroMat zeroMat_at)
open RationalDeterminantPrimeIntegral (integerMatrix integerRow)
open RationalDivision (rationalEq_of_eq)
open RationalGaussianEmbedding (scalarOne scalarZero)
open RationalIntegerNormalization (integerCode)
open RationalLocalInversion (scalarMat subst_scalarMat constVec_at scaleMat_eq_mul_left scaleMat_at)
open RationalMatrixAlgebra
open RationalSupMetric (denominatorOf subst_denominatorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def single (x : PTm n) := scalarMat x one

ipra_subst single [subst_scalarMat]

private theorem index_zero {i : PTm n} (hi : Γ ⊢[PRAAx] lt i one) : Γ ⊢[PRAAx] i ≐ zero :=
  le_antisymm (by ipra_le! with [hi]) (zero_le _)

theorem single_at (x : PTm n) : Γ ⊢[PRAAx] cell (single x) zero zero ≐ x :=
  (diagMat_diag one _ zero zero (le_refl one) (le_refl one) (.eqRefl _)).eqTrans
    (constVec_at x one zero (le_refl one))

theorem single_cell (x : PTm n) : Γ ⊢[PRAAx] rationalEq (cell (single x) zero zero) x :=
  rationalEq_of_eq (single_at x)

theorem one_by_one {A B : PTm n}
    (h : Γ ⊢[PRAAx] rationalEq (cell A zero zero) (cell B zero zero)) :
    Γ ⊢[PRAAx] matEq A B one one := by
  unfold matEq matEqRow
  ipra_enter [hi,hj] with [h] using [subst_cell,subst_rationalEq]
  exact rationalEq_congr (cell_congr (.eqRefl _) (index_zero hi).eqSymm (index_zero hj).eqSymm)
    (cell_congr (.eqRefl _) (index_zero hi).eqSymm (index_zero hj).eqSymm) h

theorem single_congr {x y : PTm n} (h : Γ ⊢[PRAAx] rationalEq x y) :
    Γ ⊢[PRAAx] matEq (single x) (single y) one one :=
  one_by_one (rationalEq_congr (single_at x).eqSymm (single_at y).eqSymm h)

theorem single_mul (x y : PTm n) :
    Γ ⊢[PRAAx] matEq (matMul (single x) (single y) one one one) (single (multiply x y)) one one := by
  refine matEq_trans (matEq_symm (scaleMat_eq_mul_left x (single y) one one)) ?_
  refine one_by_one (rationalEq_of_eq ?_)
  exact (scaleMat_at _ _ _ _ _ _ (le_refl one) (le_refl one)).eqTrans
    ((multiply_congr (.eqRefl x) (single_at y)).eqTrans (single_at _).eqSymm)

theorem single_add (x y : PTm n) :
    Γ ⊢[PRAAx] matEq (matAdd (single x) (single y) one one) (single (add x y)) one one := by
  refine one_by_one (rationalEq_of_eq ?_)
  exact (matAdd_at _ _ _ _ _ _ (le_refl one) (le_refl one)).eqTrans
    ((add_congr (single_at x) (single_at y)).eqTrans (single_at _).eqSymm)

theorem single_one : Γ ⊢[PRAAx] matEq (single scalarOne) (identityMat one) one one :=
  one_by_one (rationalEq_of_eq ((single_at _).eqTrans
    (identityMat_diag one zero zero (le_refl one) (le_refl one) (.eqRefl _)).eqSymm))

theorem single_zero : Γ ⊢[PRAAx] matEq (single scalarZero) (zeroMat one one) one one :=
  one_by_one (rationalEq_of_eq ((single_at _).eqTrans
    (zeroMat_at one one zero zero (le_refl one) (le_refl one)).eqSymm))

theorem single_integral {x : PTm n} (h : Γ ⊢[PRAAx] denominatorOf x ≐ one) :
    Γ ⊢[PRAAx] integerMatrix (single x) one := by
  unfold integerMatrix integerRow
  ipra_enter [hi,hj] with [h] using [subst_cell,subst_single,subst_denominatorOf]
  exact (denominatorOf_congr ((cell_congr (.eqRefl _) (index_zero hi) (index_zero hj)).eqTrans
    (single_at _))).eqTrans h

theorem single_integer (z : ZT n) : Γ ⊢[PRAAx] integerMatrix (single (integerCode z)) one :=
  single_integral (congrSucc (snd_pair _ zero))

#print axioms single_cell
#print axioms single_congr
#print axioms single_mul
#print axioms single_add
#print axioms single_one
#print axioms single_zero
#print axioms single_integer

end LeanProofs.IPRA.Analysis.RationalSingleBlock
