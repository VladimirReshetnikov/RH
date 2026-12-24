import IPRADerivations.Analysis.LinearAlgebra.Local.RationalElementaryMatrices

/-! # Scaling one column and subtracting it from the others

Right multiplication scales column zero by u. It subtracts the original
column zero from each remaining column. The table works for every scalar u. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalColumnDifference

open_ipra
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalFiberVandermonde (table subst_table)
open RationalAlgebra (add_congr multiply_congr multiply_negative)
open RationalArgmin (rationalEq)
open RationalArithmetic (multiply negative subst_negative)
open RationalDivision (subtract multiply_eq_zero_right negative_rationalEq_congr
  rationalEq_multiply_one_right rationalEq_of_eq rationalEq_trans)
open RationalElementaryMatrices (matMul_add_col)
open RationalGaussianEmbedding (scalarZero scalarOne subst_scalarZero subst_scalarOne)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {b r i j : PTm n}

private def body : PTm 3 :=
  condVal (isEq (var 0) zero)
    (condVal (isEq (var 1) zero) (var 2) (negative scalarOne))
    (condVal (isEq (var 0) (var 1)) scalarOne scalarZero)

def difference (r u : PTm n) := table body r r u

ipra_subst difference [subst_table]

theorem difference_at (u : PTm n) (hi : Γ ⊢[PRAAx] lt i r) (hj : Γ ⊢[PRAAx] lt j r) :
    Γ ⊢[PRAAx] cell (difference r u) i j ≐
      condVal (isEq i zero) (condVal (isEq j zero) u (negative scalarOne))
        (condVal (isEq i j) scalarOne scalarZero) := by
  ipra_table hi hj [body, subst_condVal, subst_isEq, subst_negative, subst_scalarOne, subst_scalarZero]

theorem corner (u : PTm n) (hr : Γ ⊢[PRAAx] lt zero r) :
    Γ ⊢[PRAAx] cell (difference r u) zero zero ≐ u :=
  ((difference_at u hr hr).eqTrans (condVal_one (isEq_self zero))).eqTrans
    (condVal_one (isEq_self zero))

theorem first_row (u : PTm n) (hr : Γ ⊢[PRAAx] lt zero r)
    (hj : Γ ⊢[PRAAx] lt j r) (pos : Γ ⊢[PRAAx] lt zero j) :
    Γ ⊢[PRAAx] cell (difference r u) zero j ≐ negative scalarOne :=
  ((difference_at u hr hj).eqTrans (condVal_one (isEq_self zero))).eqTrans
    (condVal_zero (isEq_of_ne (Order.ne_symm (Common.ne_of_lt pos))))

theorem diagonal (u : PTm n) (hj : Γ ⊢[PRAAx] lt j r) (pos : Γ ⊢[PRAAx] lt zero j) :
    Γ ⊢[PRAAx] cell (difference r u) j j ≐ scalarOne :=
  ((difference_at u hj hj).eqTrans
    (condVal_zero (isEq_of_ne (Order.ne_symm (Common.ne_of_lt pos))))).eqTrans
    (condVal_one (isEq_self j))

theorem off (u : PTm n) (hi : Γ ⊢[PRAAx] lt i r) (hj : Γ ⊢[PRAAx] lt j r)
    (nz : Γ ⊢[PRAAx] neg (i ≐ zero)) (ne : Γ ⊢[PRAAx] neg (i ≐ j)) :
    Γ ⊢[PRAAx] cell (difference r u) i j ≐ scalarZero :=
  ((difference_at u hi hj).eqTrans (condVal_zero (isEq_of_ne nz))).eqTrans
    (condVal_zero (isEq_of_ne ne))

theorem below (u : PTm n) (hi : Γ ⊢[PRAAx] lt i r) (hj : Γ ⊢[PRAAx] lt j r)
    (hji : Γ ⊢[PRAAx] lt j i) : Γ ⊢[PRAAx] cell (difference r u) i j ≐ scalarZero :=
  off u hi hj (Order.ne_symm (Common.ne_of_lt (lt_of_le_of_lt (zero_le j) hji)))
    (Order.ne_symm (Common.ne_of_lt hji))

theorem first_column (S u : PTm n) (hi : Γ ⊢[PRAAx] lt i b) (hr : Γ ⊢[PRAAx] lt zero r) :
    Γ ⊢[PRAAx] cell (matMul S (difference r u) b r r) i zero ≐ multiply (cell S i zero) u := by
  refine (matMul_cell_single hi hr hr ?_).eqTrans (multiply_congr (.eqRefl _) (corner u hr))
  ipra_enter [hk,ne] with [hr] using [subst_difference]
  exact multiply_eq_zero_right (rationalEq_of_eq (off _ hk hr ne ne))

theorem other_column (S u : PTm n) (hi : Γ ⊢[PRAAx] lt i b) (hr : Γ ⊢[PRAAx] lt zero r)
    (hj : Γ ⊢[PRAAx] lt j r) (pos : Γ ⊢[PRAAx] lt zero j) :
    Γ ⊢[PRAAx] rationalEq (cell (matMul S (difference r u) b r r) i j)
      (subtract (cell S i j) (cell S i zero)) := by
  refine rationalEq_trans (matMul_add_col hi hj hj hr (Order.ne_symm (Common.ne_of_lt pos))
    (diagonal u hj pos) (first_row u hr hj pos) ?_) ?_
  · ipra_enter [hk,nj,nz] with [hj] using [subst_difference]
    exact off _ hk hj nz nj
  · exact rationalEq_of_eq (add_congr (.eqRefl _) ((multiply_negative _ _).eqTrans
      (negative_rationalEq_congr (rationalEq_multiply_one_right _))))

#print axioms difference_at
#print axioms corner
#print axioms first_row
#print axioms diagonal
#print axioms off
#print axioms below
#print axioms first_column
#print axioms other_column

end LeanProofs.IPRA.Analysis.RationalColumnDifference
