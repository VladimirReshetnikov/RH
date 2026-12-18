import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.SpreadSingularProduct

/-! Read tuple entries in the row and column format of the
finite adjoint identity. Both conversions give exact sums
of ordinary integers before reduction. -/

set_option autoImplicit false
set_option maxHeartbeats 520000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular

open_ipra exports
open SpreadKrylov hiding digit
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open LeanProofs.IPRA.Foundations.BoundedReflection (allB exB wit all_elim all_intro all_cases ex_elim ex_intro ex_least ex_cases one_ne_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def entries : PTm 3 :=
  let t := var 2
  cell (fstT (fstT t)) (sndT (fstT t)) (fstT (sndT t)) (sndT (sndT t)) (var 0) (var 1)

theorem entries_at (p N w l i j : PTm n) :
    Γ ⊢[PRAAx] inst3 entries i j (args p N w l) ≐ cell p N w l i j := by
  unfold args
  ipra_eval [entries,subst_cell]

theorem row_dot (p N w l u i : PTm n) :
    Γ ⊢[PRAAx] dot (rowB entries) vectorDigit N (pairT i (args p N w l)) (pairT p u) ≐
      rowValue p N w l u i := by
  unfold dot rowValue
  refine sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [_hj] using [subst_rowData,subst_args]
  ipra_rw [mixed_at,row_at,entries_at,coordinates_at,factor_at]
    using [subst_inst2,subst_inst3,subst_cell,subst_digit]

theorem column_dot (p N a b l i j : PTm n) (hp : Γ ⊢[PRAAx] le two p) :
    Γ ⊢[PRAAx] dot (rowB entries) (colB entries) N
      (pairT i (args p N a l)) (pairT j (args p N b l)) ≐
      rowValue p N a l (column p N b l j) i := by
  unfold dot rowValue
  refine sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hk] with [hp] using [subst_rowData,subst_args,subst_column]
  ipra_rw [mixed_at,row_at,col_at,entries_at,entries_at,factor_at,column_digit _ _ _ _ _ _ hp hk]
    using [subst_inst2,subst_inst3,subst_cell,subst_digit,subst_column]

#print axioms row_dot
#print axioms column_dot

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular
