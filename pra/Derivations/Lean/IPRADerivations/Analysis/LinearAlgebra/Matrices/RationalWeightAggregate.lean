import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOmittedRows

/-! # Combine the weights of a matrix family before summing the samples

The row index of the new weight program is the number of original
rows. A single weighted sum over the samples gives the total even
when none of the original row sums vanish. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.Analysis.RationalMatrixFamilies

open_ipra
open RationalFiniteSum (sum subst_sum)
open RationalGreedySubspaceSelection (matSum)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {W F G : PTm 2} {I J z x m : PTm n}

def aggregate (W : PTm 2) : PTm 2 := sum W (var 0) (var 1)

theorem aggregate_at (W : PTm 2) (I j z : PTm n) :
    weightAt (aggregate W) I j z = sum W I (pairT j z) := by
  change Syn.subst ![I,pairT j z] (aggregate W) = _
  simp only [aggregate,subst_sum,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]

theorem aggregate_column (W G : PTm 2) (I j m z x : PTm n) :
    Γ ⊢[PRAAx] matEq (inst2 (columnTotals (distributed W G)) j
      (totalsData I m (weightsData m z x))) (contributionAt (aggregate W) G I j m z x) m m := by
  refine matEq_trans (distributed_column W G j I m z x) (matEq_symm (matEq_of_eq ?_))
  rw [← aggregate_at]
  exact contribution_at _ _ _ _ _ _ _

theorem sum_aggregate
    (rows : Γ ⊢[PRAAx] agrees F (rowTotals (distributed W G)) I z (totalsData J m (weightsData m z x)) m) :
    Γ ⊢[PRAAx] matEq (matSum F I z m) (sumAt (aggregate W) G I J m z x) m m := by
  refine matEq_trans (sum_agrees rows) (matEq_trans (matrix_fubini _ _ _ _ _) ?_)
  apply sum_agrees
  unfold agrees
  ipra_enter [_hj] using [subst_matEq,subst_inst2,subst_totalsData,subst_weightsData]
  simpa only [contributionAt,GaussianRationalFubini.row_body_at,totalsData,Syn.shift] using
    (aggregate_column W G (Syn.shift I) (var 0) (Syn.shift m) (Syn.shift z) (Syn.shift x))

#print axioms aggregate_at
#print axioms sum_aggregate

end LeanProofs.IPRA.Analysis.RationalMatrixFamilies
