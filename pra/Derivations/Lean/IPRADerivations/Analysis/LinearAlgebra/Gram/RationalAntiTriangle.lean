import IPRADerivations.Core.SpecializeTactic
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalReverseRows
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTriangularDeterminant

/-! # Reversing the rows of a matrix with units on the antidiagonal -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph

open_ipra
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open RationalArgmin (rationalEq subst_rationalEq)
open RationalDivision (rationalEq_trans rationalEq_of_eq)
open RationalGaussianEmbedding (scalarZero scalarOne subst_scalarZero subst_scalarOne)
open RationalMatrixAlgebra (subst_up_shift)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalTriangularDeterminant (upperTriangular upperTriangularRow unitDiagonal
  unit_upper_triangular_determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A t i j : PTm n}

def antiUnit (A t : PTm n) :=
  Fm.all (lt (var 0) (succ (Syn.shift t)) ⟶
    .all (lt (var 0) (succ (Syn.shift (Syn.shift t))) ⟶
      (lt (var 1 + var 0) (Syn.shift (Syn.shift t)) ⟶
        rationalEq (cell (Syn.shift (Syn.shift A)) (var 1) (var 0)) scalarZero) ⋏
      (var 1 + var 0 ≐ Syn.shift (Syn.shift t) ⟶
        rationalEq (cell (Syn.shift (Syn.shift A)) (var 1) (var 0)) scalarOne)))

ipra_subst antiUnit [Syn.shift_subst,Syn.subst_shift,subst_rationalEq,subst_cell,
  subst_scalarZero,subst_scalarOne]

theorem antiUnit_at (a : Γ ⊢[PRAAx] antiUnit A t)
    (hi : Γ ⊢[PRAAx] lt i (succ t)) (hj : Γ ⊢[PRAAx] lt j (succ t)) :
    Γ ⊢[PRAAx] (lt (i+j) t ⟶ rationalEq (cell A i j) scalarZero) ⋏
      (i+j ≐ t ⟶ rationalEq (cell A i j) scalarOne) := by
  ipra_specialize a at i as row with [hi] using [antiUnit,subst_up_shift,subst_rationalEq,
    subst_cell,subst_scalarZero,subst_scalarOne]
  ipra_elim row at j with [hj] using [subst_rationalEq,subst_cell,subst_scalarZero,subst_scalarOne]

private theorem row_index (hi : Γ ⊢[PRAAx] lt i (succ t)) :
    Γ ⊢[PRAAx] lt (monus t i) (succ t) ⋏ monus t i + i ≐ t :=
  .andI (Order.lt_succ_of_le (Common.monus_le_self t i))
    ((add_comm _ _).eqTrans (eq_add_of_le (Order.le_of_lt_succ hi)).eqSymm)

theorem reversed_det (a : Γ ⊢[PRAAx] antiUnit A t) :
    Γ ⊢[PRAAx] rationalEq (determinant (reverseRows A t) (succ t)) scalarOne := by
  apply unit_upper_triangular_determinant
  · unfold upperTriangular upperTriangularRow
    ipra_enter [hi,hj,hji] with [a] using [subst_antiUnit,subst_rationalEq,subst_cell,
      subst_reverseRows,subst_scalarZero]
    have idx := row_index hi
    refine rationalEq_trans (rationalEq_of_eq (reverseRows_at _ _ _ _ hi hj))
      ((antiUnit_at a idx.andE₁ hj).andE₁.impE ?_)
    ipra_le! with [hji,idx.andE₂]
  · unfold unitDiagonal
    ipra_enter [hi] with [a] using [subst_antiUnit,subst_rationalEq,subst_cell,
      subst_reverseRows,subst_scalarOne]
    have idx := row_index hi
    exact rationalEq_trans (rationalEq_of_eq (reverseRows_at _ _ _ _ hi hi))
      ((antiUnit_at a idx.andE₁ hi).andE₂.impE idx.andE₂)

#print axioms reversed_det

end LeanProofs.IPRA.Analysis.RationalMetricGraph
