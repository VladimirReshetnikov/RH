import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixVanish
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixFubini

/-! # Redistributing a matrix sum before proving cancellation

Keep the total of each column, but allow a new number of rows and
a new distribution along each column. The original rows need not
vanish individually, even if every new row does. -/

set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 14000

namespace LeanProofs.IPRA.Analysis.RationalMatrixFamilies

open_ipra
open RationalBlockTriangular (zeroMat)
open RationalMatrixAlgebra
open RationalGreedySubspaceSelection (matSum)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {F : PTm 2} {T U : PTm 3} {I J K s x y z N : PTm n}

def totalsData (N s x : PTm n) := pairT N (pairT s x)

ipra_subst totalsData

theorem sum_by_rows (columns : Γ ⊢[PRAAx] agrees F (columnTotals T) J y (totalsData I s x) s) :
    Γ ⊢[PRAAx] matEq (matSum F J y s) (matSum (rowTotals T) I (totalsData J s x) s) s s :=
  matEq_trans (sum_agrees columns) (matEq_symm (matrix_fubini T I J s x))

theorem redistribute (rows : Γ ⊢[PRAAx] agrees F (rowTotals T) N z (totalsData J s x) s)
    (balance : Γ ⊢[PRAAx] agrees (columnTotals T) (columnTotals U) J
      (totalsData N s x) (totalsData K s y) s) :
    Γ ⊢[PRAAx] matEq (matSum F N z s) (matSum (rowTotals U) K (totalsData J s y) s) s s :=
  matEq_trans (sum_agrees rows) (matEq_trans (matrix_fubini T N J s x) (sum_by_rows balance))

def nullRows (T : PTm 3) (K J s y : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift K) ⟶
    matEq (matSum (GaussianRationalFubini.rowBody T) (Syn.shift J) (pairT (var 0) (Syn.shift y)) (Syn.shift s))
      (zeroMat (Syn.shift s) (Syn.shift s)) (Syn.shift s) (Syn.shift s))

theorem total_of_null_rows (cancel : Γ ⊢[PRAAx] nullRows U K J s y) :
    Γ ⊢[PRAAx] matEq (matSum (rowTotals U) K (totalsData J s y) s) (zeroMat s s) s s := by
  apply sum_vanishes
  unfold vanishes
  ipra_enter [hk] using [subst_matEq,subst_inst2,subst_totalsData,RationalBlockTriangular.subst_zeroMat]
  exact matEq_trans (matEq_of_eq (rowTotals_at U _ _ _ _)) (cancel.allOpen.wk.impE hk)

theorem cancel_by_rows (columns : Γ ⊢[PRAAx] agrees F (columnTotals U) J z (totalsData K s y) s)
    (cancel : Γ ⊢[PRAAx] nullRows U K J s y) :
    Γ ⊢[PRAAx] matEq (matSum F J z s) (zeroMat s s) s s :=
  matEq_trans (sum_by_rows columns) (total_of_null_rows cancel)

theorem cancel_redistributed (rows : Γ ⊢[PRAAx] agrees F (rowTotals T) N z (totalsData J s x) s)
    (balance : Γ ⊢[PRAAx] agrees (columnTotals T) (columnTotals U) J
      (totalsData N s x) (totalsData K s y) s)
    (cancel : Γ ⊢[PRAAx] nullRows U K J s y) :
    Γ ⊢[PRAAx] matEq (matSum F N z s) (zeroMat s s) s s :=
  matEq_trans (redistribute rows balance) (total_of_null_rows cancel)

#print axioms sum_by_rows
#print axioms redistribute
#print axioms total_of_null_rows
#print axioms cancel_by_rows
#print axioms cancel_redistributed

end LeanProofs.IPRA.Analysis.RationalMatrixFamilies
