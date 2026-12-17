import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceMiddleChart
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockBases
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalGreedyImages

/-! # Column bounds on block diagonal sums

When the metric and the columns split into matching blocks, the Gram
matrix splits into the same blocks. Each column inherits its original
bound without any factor depending on the number of summands. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalFullRankSolver

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open RationalArgmin (rationalLE subst_rationalLE)
open RationalBlockMatrices (blockDiagMat subst_blockDiagMat blockDiagMat_tl blockDiagMat_br)
open RationalDivision (rationalEq_of_eq rationalEq_symm rationalEq_trans)
open RationalIndependentColumns (columnCap subst_columnCap column_cap_at cap_empty)
open RationalIntegralPlane (gram_sum)
open RationalMatrixAlgebra (matEq_at)
open RationalOrthogonalBasis (colVec subst_colVec rationalLE_of_rationalEq_left
  metricGram_diag_eq_quadForm)
open RationalPositiveDefiniteInverse (quadForm subst_quadForm)

variable {n : ℕ} {Γ : List (Fm PTm n)} {G H X Y a p q j m N i : PTm n}

private theorem sum_at (hx : Γ ⊢[PRAAx] columnCap G X p p a)
    (hy : Γ ⊢[PRAAx] columnCap H Y q q a) (hj : Γ ⊢[PRAAx] lt j (p+q)) :
    Γ ⊢[PRAAx] rationalLE (quadForm (blockDiagMat G H p q)
      (colVec (blockDiagMat X Y p q) (p+q) j) (p+q)) a := by
  have diag := rationalEq_trans (rationalEq_symm (metricGram_diag_eq_quadForm _ _ _ _ _ hj))
    (matEq_at (gram_sum G H X Y p q) hj hj)
  refine rationalLE_of_rationalEq_left (rationalEq_symm diag) ?_
  ipra_cases (lt_or_le j p) as [early,late] with [hx,hy,hj]
  · exact rationalLE_of_rationalEq_left (rationalEq_symm (rationalEq_trans
      (rationalEq_of_eq (blockDiagMat_tl _ _ _ _ _ _ early early))
      (metricGram_diag_eq_quadForm _ _ _ _ _ early))) (column_cap_at hx early)
  · have split := eq_add_of_le late
    have last : le p j :: Γ ⊢[PRAAx] lt (monus j p) q := by ipra_le! with [split,hj]
    exact rationalLE_of_rationalEq_left (rationalEq_symm (rationalEq_trans
      (rationalEq_of_eq (blockDiagMat_br _ _ _ _ _ _ late hj late hj))
      (metricGram_diag_eq_quadForm _ _ _ _ _ last))) (column_cap_at hy last)

theorem column_cap_sum (hx : Γ ⊢[PRAAx] columnCap G X p p a)
    (hy : Γ ⊢[PRAAx] columnCap H Y q q a) :
    Γ ⊢[PRAAx] columnCap (blockDiagMat G H p q) (blockDiagMat X Y p q) (p+q) (p+q) a := by
  unfold columnCap
  ipra_enter [hj] with [hx,hy] using
    [subst_columnCap,subst_blockDiagMat,subst_rationalLE,subst_quadForm,subst_colVec]
  exact sum_at hx hy hj

def blockCaps (G X m N a : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    columnCap (entry (Syn.shift G) (var 0)) (entry (Syn.shift X) (var 0))
      (Syn.shift m) (Syn.shift m) (Syn.shift a))

ipra_subst blockCaps [Syn.shift_subst,Syn.subst_shift,subst_columnCap,subst_entry]

theorem blockCaps_at (h : Γ ⊢[PRAAx] blockCaps G X m N a) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] columnCap (entry G i) (entry X i) m m a := by
  ipra_elim h at i with [hi] using [blockCaps,subst_columnCap,subst_entry]

theorem column_cap_bases (h : Γ ⊢[PRAAx] blockCaps G X m N a) :
    Γ ⊢[PRAAx] columnCap (blockBases G m N) (blockBases X m N) (N*m) (N*m) a := by
  ipra_binduct_upto N using [subst_columnCap,subst_blockBases]
  · ipra_rw [zero_mul] using [subst_columnCap]
    exact cap_empty _ _ _ _
  · ipra_step [ih,hi] with [h] using [subst_blockCaps,subst_columnCap,subst_blockBases]
    ipra_rw [blockBases_succ,blockBases_succ,succ_mul] using [subst_columnCap]
    exact column_cap_sum ih (blockCaps_at h hi)

#print axioms column_cap_sum
#print axioms column_cap_bases

end LeanProofs.IPRA.Analysis.RationalFullRankSolver
