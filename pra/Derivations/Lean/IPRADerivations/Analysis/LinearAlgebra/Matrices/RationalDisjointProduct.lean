import IPRADerivations.Core.LogicTactics
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalStarAlgebraTraceForm
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSeparatedPair

/-! # Products of a row and a column with disjoint supports -/

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace LeanProofs.IPRA.Analysis.RationalRowClass

open_ipra
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open RationalArgmin (rationalEq subst_rationalEq)
open RationalBlockTriangular (zeroMat zeroMat_at subst_zeroMat matMul_zero_left matMul_zero_right)
open RationalDivision (rationalEq_refl rationalEq_trans rationalEq_symm rationalEq_of_eq)
open RationalGaussianEmbedding (scalarZero subst_scalarZero)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {A B G H M N K i j k a b x : PTm n}

open RationalArithmetic (multiply)
open RationalDivision (multiply_rationalEq_congr multiply_zero_left multiply_zero_right)
open RationalFiniteSum (sum_ext termwiseEq)
open RationalStarAlgebraTraceForm (matMul_cell_eq_ratSum inst2_matMulSumBody)

def disjoint (A B i j K : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift K) ⟶
    rationalEq (cell (Syn.shift A) (Syn.shift i) (var 0)) scalarZero ⋎
    rationalEq (cell (Syn.shift B) (var 0) (Syn.shift j)) scalarZero)

ipra_subst disjoint [Syn.subst_shift,Syn.shift_subst,subst_cell,subst_rationalEq,subst_scalarZero]

theorem disjoint_at (ok : Γ ⊢[PRAAx] disjoint A B i j K) (hk : Γ ⊢[PRAAx] lt k K) :
    Γ ⊢[PRAAx] rationalEq (cell A i k) scalarZero ⋎ rationalEq (cell B k j) scalarZero := by
  ipra_elim ok at k with [hk] using [disjoint,subst_rationalEq,subst_cell,subst_scalarZero]

private theorem vanishes {s t : PTm n}
    (ok : Γ ⊢[PRAAx] rationalEq s scalarZero ⋎ rationalEq t scalarZero) :
    Γ ⊢[PRAAx] multiply s t ≐ scalarZero := by
  ipra_rcases ok as left | right
  · exact (multiply_rationalEq_congr left (rationalEq_refl _)).eqTrans (multiply_zero_left _)
  exact (multiply_rationalEq_congr (rationalEq_refl _) right).eqTrans (multiply_zero_right _)

theorem product_zero (ok : Γ ⊢[PRAAx] disjoint A B i j K)
    (hi : Γ ⊢[PRAAx] lt i M) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] rationalEq (cell (matMul A B M K N) i j) scalarZero := by
  have z := rationalEq_trans (matEq_at (matMul_zero_left M K N B) hi hj)
    (rationalEq_of_eq (zeroMat_at M N i j hi hj))
  refine rationalEq_trans (matMul_cell_eq_ratSum A B M K N i j hi hj)
    (rationalEq_trans ?_ (rationalEq_trans
      (rationalEq_symm (matMul_cell_eq_ratSum (zeroMat M K) B M K N i j hi hj)) z))
  refine rationalEq_of_eq (sum_ext _ _ K _ _ ?_)
  unfold termwiseEq
  ipra_enter [hk] with [hi,ok] using [subst_pairT,subst_disjoint,subst_zeroMat]
  have dz := vanishes (disjoint_at ok hk)
  have zz := rationalEq_of_eq (zeroMat_at _ _ _ _ hi hk)
  exact rationalEq_of_eq ((inst2_matMulSumBody _ _ _ _ _).eqTrans
    (dz.eqTrans ((vanishes (.orI₁ zz)).eqSymm.eqTrans (inst2_matMulSumBody _ _ _ _ _).eqSymm)))

#print axioms product_zero

end LeanProofs.IPRA.Analysis.RationalRowClass
