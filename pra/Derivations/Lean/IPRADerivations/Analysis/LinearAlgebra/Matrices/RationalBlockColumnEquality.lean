import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixSlices

/-! # Equality of rational columns by consecutive blocks

The quotient and remainder of a row number locate its block and its
position in that block. The test compares rational values, so equivalent
fraction codes are allowed. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalBlockMatrices

open_ipra
open GaussianPolynomialDeterminantTerms (subst_cell)
open RationalArgmin (rationalEq_congr subst_rationalEq)
open RationalLocalDefect (matEq_subMat)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {A B U h i : PTm n}

def sameColumnBlocks (A B U h : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift U) ⟶
    matEq (subMat (Syn.shift A) (var 0*Syn.shift h) zero (Syn.shift h) one)
      (subMat (Syn.shift B) (var 0*Syn.shift h) zero (Syn.shift h) one) (Syn.shift h) one)

ipra_subst sameColumnBlocks [subst_subMat,subst_matEq]

theorem sameColumnBlocks_at (e : Γ ⊢[PRAAx] sameColumnBlocks A B U h)
    (hi : Γ ⊢[PRAAx] lt i U) :
    Γ ⊢[PRAAx] matEq (subMat A (i*h) zero h one) (subMat B (i*h) zero h one) h one := by
  ipra_elim e at i with [hi] using [sameColumnBlocks,subst_matEq,subst_subMat]

theorem matEq_column_of_blocks (hh : Γ ⊢[PRAAx] le one h)
    (e : Γ ⊢[PRAAx] sameColumnBlocks A B U h) :
    Γ ⊢[PRAAx] matEq A B (U*h) one := by
  unfold matEq matEqRow
  ipra_enter [hi,hj] with [hh,e] using [subst_sameColumnBlocks,subst_cell,subst_rationalEq]
  have pos := Common.pos_of_one_le hh
  have q := Division.quo_lt_of_lt_mul pos (lt_congr (.eqRefl _) (mul_comm _ _) hi)
  have d := div_mod_at (x := var 1) pos
  have row := d.andE₁.eqTrans (congrAdd (mul_comm _ _) (.eqRefl _))
  refine rationalEq_congr ?_ ?_ (matEq_at (sameColumnBlocks_at e q) d.andE₂ hj)
  all_goals
    exact (subMat_at _ _ _ _ _ _ _ d.andE₂ hj).eqTrans
      (cell_congr (.eqRefl _) row.eqSymm (zero_add _))

theorem sameColumnBlocks_of_matEq (e : Γ ⊢[PRAAx] matEq A B (U*h) one) :
    Γ ⊢[PRAAx] sameColumnBlocks A B U h := by
  unfold sameColumnBlocks
  ipra_enter [hi] with [e] using [subst_matEq,subst_subMat]
  exact matEq_subMat (Order.mul_add_le_mul_of_lt hi) (Order.le_of_eq (zero_add one)) e

#print axioms subst_sameColumnBlocks
#print axioms sameColumnBlocks_at
#print axioms matEq_column_of_blocks
#print axioms sameColumnBlocks_of_matEq

end LeanProofs.IPRA.Analysis.RationalBlockMatrices
