import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.SpreadSingularTupleValid
import IPRADerivations.Combinatorics.WeightedTests.MatrixCodePaths

/-! # Entrywise equality in the two tuple encodings

Use the common row order to compare a cell of a packed tuple
with an entry in its matrix code. Bounded tuples are determined
by their entries. -/

set_option autoImplicit false
set_option maxHeartbeats 570000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p N s a b l i j : PTm n}

theorem entry_cell (N a l i j : PTm n) :
    Γ ⊢[PRAAx] matrixEntry p N (Tuple.get p N a l) i j ≐ cell p N a l i j := by
  unfold matrixEntry Tuple.get Combinatorics.WeightedTests.ResiduePivot.Coded.size cell base
  ipra_rw [pw_pow p N N] using [subst_digit]

def cellsAgree (p N s a b : PTm n) :=
  Fm.all (Fm.all (Fm.all (
    lt (var 2) (Syn.shift (Syn.shift (Syn.shift s))) ⟶
    lt (var 1) (Syn.shift (Syn.shift (Syn.shift N))) ⟶
    lt (var 0) (Syn.shift (Syn.shift (Syn.shift N))) ⟶
    cell (Syn.shift (Syn.shift (Syn.shift p))) (Syn.shift (Syn.shift (Syn.shift N)))
      (Syn.shift (Syn.shift (Syn.shift a))) (var 2) (var 1) (var 0) ≐
    cell (Syn.shift (Syn.shift (Syn.shift p))) (Syn.shift (Syn.shift (Syn.shift N)))
      (Syn.shift (Syn.shift (Syn.shift b))) (var 2) (var 1) (var 0))))

ipra_subst cellsAgree [Syn.subst_shift,Syn.shift_subst,subst_cell]

theorem cells_at (h : Γ ⊢[PRAAx] cellsAgree p N s a b) (hl : Γ ⊢[PRAAx] lt l s)
    (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] cell p N a l i j ≐ cell p N b l i j := by
  ipra_elims h at [l,i,j] with [hl,hi,hj] using [cellsAgree,subst_cell]

theorem cells_ext (hp : Γ ⊢[PRAAx] le two p) (hn : Γ ⊢[PRAAx] le one N)
    (ha : Γ ⊢[PRAAx] lt a (volume p N s)) (hb : Γ ⊢[PRAAx] lt b (volume p N s))
    (h : Γ ⊢[PRAAx] cellsAgree p N s a b) : Γ ⊢[PRAAx] a ≐ b := by
  refine columns_ext _ _ _ _ _ hp hn ha hb ?_
  unfold columnsAgree
  ipra_enter [hl,hj] with [hp,h] using [subst_column,subst_cellsAgree]
  refine Combinatorics.WeightedTests.ResiduePivot.digit_ext (le_trans Common.one_le_two hp)
    (column_lt _ _ _ _ _ hp) (column_lt _ _ _ _ _ hp) ?_
  ipra_enter [hi] with [hp,h,hl,hj] using [subst_column,subst_cellsAgree,subst_digit]
  exact (column_digit _ _ _ _ _ _ hp hi).eqTrans
    ((cells_at h hl hi hj).eqTrans (column_digit _ _ _ _ _ _ hp hi).eqSymm)

#print axioms entry_cell
#print axioms cells_ext

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular
