import IPRADerivations.Core.LogicTactics
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPaddedSupport
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalStarAlgebraTraceForm

/-! # Restricting a product to supported columns

A left factor with zero columns from p onward only tests the first
p rows of the right factor. No relative bound on p and r is needed. -/

set_option autoImplicit false
set_option maxHeartbeats 660000

namespace LeanProofs.IPRA.Analysis.RationalSplitColumn

open_ipra
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open RationalArgmin (rationalEq subst_rationalEq)
open RationalArithmetic (multiply)
open RationalBlockTriangular (zeroMat_at)
open RationalDivision (rationalEq_refl rationalEq_trans rationalEq_symm rationalEq_of_eq
  multiply_rationalEq_congr multiply_zero_left)
open RationalFiniteSum (sum_ext termwiseEq)
open RationalGaussianEmbedding (scalarZero)
open RationalMatrixAlgebra
open RationalOrthogonalBasis (colVec_at)
open RationalStarAlgebraTraceForm (matMul_cell_eq_ratSum inst2_matMulSumBody)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A Y J m r p N i j k : PTm n}

private theorem term (tail : Γ ⊢[PRAAx] tailZero A m r p) (eq : Γ ⊢[PRAAx] agreeTop Y J p N)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j N) (hk : Γ ⊢[PRAAx] lt k r) :
    Γ ⊢[PRAAx] multiply (cell A i k) (cell Y k j) ≐ multiply (cell A i k) (cell J k j) := by
  ipra_rcases lt_or_le k p as top | bot with [tail,eq,hi,hj,hk]
  · exact multiply_rationalEq_congr (rationalEq_refl _) (matEq_at eq top hj)
  have zeroEntry : le p k :: Γ ⊢[PRAAx] rationalEq (cell A i k) scalarZero :=
    rationalEq_trans (rationalEq_of_eq (colVec_at A m k i hi).eqSymm)
      (rationalEq_trans (matEq_at (tail_at tail hk bot) hi (le_refl one))
        (rationalEq_of_eq (zeroMat_at m one i zero hi (le_refl one))))
  have vanish (x : PTm n) := (multiply_rationalEq_congr zeroEntry
    (rationalEq_refl x)).eqTrans (multiply_zero_left x)
  exact (vanish _).eqTrans (vanish _).eqSymm

theorem truncate_at (tail : Γ ⊢[PRAAx] tailZero A m r p) (eq : Γ ⊢[PRAAx] agreeTop Y J p N)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] rationalEq (cell (matMul A Y m r N) i j) (cell (matMul A J m r N) i j) := by
  refine rationalEq_trans (matMul_cell_eq_ratSum A Y m r N i j hi hj)
    (rationalEq_trans ?_ (rationalEq_symm (matMul_cell_eq_ratSum A J m r N i j hi hj)))
  refine rationalEq_of_eq (sum_ext _ _ r _ _ ?_)
  unfold termwiseEq
  ipra_enter [hk] with [tail,eq,hi,hj] using [subst_pairT,subst_tailZero,subst_agreeTop]
  exact rationalEq_of_eq ((inst2_matMulSumBody _ _ _ _ _).eqTrans
    ((term tail eq hi hj hk).eqTrans (inst2_matMulSumBody _ _ _ _ _).eqSymm))

theorem truncate (tail : Γ ⊢[PRAAx] tailZero A m r p) (eq : Γ ⊢[PRAAx] agreeTop Y J p N) :
    Γ ⊢[PRAAx] matEq (matMul A Y m r N) (matMul A J m r N) m N := by
  unfold matEq matEqRow
  ipra_enter [hi,hj] with [tail,eq] using [subst_cell,subst_rationalEq,subst_matMul,subst_tailZero,subst_agreeTop]
  exact truncate_at tail eq hi hj

#print axioms truncate

end LeanProofs.IPRA.Analysis.RationalSplitColumn
