import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalGreedySubspaceSelection

/-! # Comparing a row with a sum by its scalar entries

A bounded column index already implies that row zero exists in the
square matrix sum. The comparison therefore includes empty rows. -/

set_option autoImplicit false
set_option maxHeartbeats 520000

namespace LeanProofs.IPRA.Analysis.RationalGreedySubspaceSelection

open_ipra
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open RationalArgmin (rationalEq subst_rationalEq)
open RationalDivision (rationalEq_trans rationalEq_of_eq)
open RationalFiniteSum (sum subst_sum)
open RationalMatrixAlgebra (matEq matEqRow)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F : PTm 2} {D k x N j : PTm n}

def rowSumEntries (F : PTm 2) (D k x N : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    rationalEq (cell (Syn.shift D) zero (var 0))
      (sum (matSumCellBody F) (Syn.shift k) (pairT (Syn.shift x) (pairT zero (var 0)))))

ipra_subst rowSumEntries [Syn.shift_subst,Syn.subst_shift,subst_rationalEq,subst_cell,subst_sum]

theorem rowSumEntries_at (h : Γ ⊢[PRAAx] rowSumEntries F D k x N) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] rationalEq (cell D zero j) (sum (matSumCellBody F) k (pairT x (pairT zero j))) := by
  ipra_elim h at j with [hj] using [rowSumEntries,subst_rationalEq,subst_cell,subst_sum]

theorem matEq_of_rowSumEntries (h : Γ ⊢[PRAAx] rowSumEntries F D k x N) :
    Γ ⊢[PRAAx] matEq D (matSum F k x N) one N := by
  unfold matEq matEqRow
  ipra_enter [hi,hj] with [h] using [subst_rationalEq,subst_cell,subst_matSum,subst_rowSumEntries]
  ipra_rw [Order.eq_zero_of_lt_one hi] using [subst_rationalEq,subst_cell]
  refine rationalEq_trans (rowSumEntries_at h hj) (rationalEq_of_eq ?_)
  exact (matSum_at _ _ _ _ _ _ (lt_of_le_of_lt (zero_le _) hj) hj).eqSymm

#print axioms rowSumEntries_at
#print axioms matEq_of_rowSumEntries

end LeanProofs.IPRA.Analysis.RationalGreedySubspaceSelection
