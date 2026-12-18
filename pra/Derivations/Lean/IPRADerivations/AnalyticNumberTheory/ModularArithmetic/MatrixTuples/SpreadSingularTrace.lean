import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.SpreadSingularDot

/-! Compute the matrix trace at one place. For a product, expand
each diagonal entry before reducing modulo p. The two orders
of summation give the traces of AB and BA. -/

set_option autoImplicit false
set_option maxHeartbeats 520000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular

open_ipra exports
open SpreadKrylov hiding digit
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open LeanProofs.IPRA.Foundations.BoundedReflection (allB exB wit all_elim all_intro all_cases ex_elim ex_intro ex_least ex_cases one_ne_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def diagonalEntry : PTm 2 :=
  inst3 entries (var 0) (var 0) (var 1)

def diagonalSum (p N a l : PTm n) := ap2 (sumF diagonalEntry) N (args p N a l)

ipra_subst diagonalSum

theorem diagonal_at (p N a l i : PTm n) :
    Γ ⊢[PRAAx] inst2 diagonalEntry i (args p N a l) ≐ cell p N a l i i := by
  unfold args
  ipra_eval [diagonalEntry,entries,subst_cell]

def crossed : PTm 3 :=
  let t := fstT (var 2)
  let p := fstT (fstT t)
  let N := sndT (fstT t)
  let l := sndT (var 2)
  cell p N (fstT (sndT t)) l (var 0) (var 1) * cell p N (sndT (sndT t)) l (var 1) (var 0)

theorem crossed_at (p N a b l i j : PTm n) :
    Γ ⊢[PRAAx] inst3 crossed i j (pairT (args p N a b) l) ≐
      cell p N a l i j * cell p N b l j i := by
  unfold args
  ipra_eval [crossed,subst_cell]

theorem crossed_row (p N a b l i : PTm n) (hp : Γ ⊢[PRAAx] le two p) :
    Γ ⊢[PRAAx] inst2 (oB crossed) i (pairT N (pairT (args p N a b) l)) ≐
      rowValue p N a l (column p N b l i) i := by
  refine (oB_at _ _ _ _).eqTrans (sum_congr_bounded _ _ _ _ _ ?_)
  ipra_enter [hj] with [hp] using [subst_args,subst_rowData,subst_column]
  ipra_rw [row_at,crossed_at,factor_at,column_digit _ _ _ _ _ _ hp hj]
    using [subst_inst3,subst_cell,subst_digit]

theorem crossed_col (p N a b l j : PTm n) (hp : Γ ⊢[PRAAx] le two p) :
    Γ ⊢[PRAAx] inst2 (pB crossed) j (pairT N (pairT (args p N a b) l)) ≐
      rowValue p N b l (column p N a l j) j := by
  refine (pB_at _ _ _ _).eqTrans (sum_congr_bounded _ _ _ _ _ ?_)
  ipra_enter [hi] with [hp] using [subst_args,subst_rowData,subst_column]
  ipra_rw [col_at,crossed_at,factor_at,column_digit _ _ _ _ _ _ hp hi,mul_comm]
    using [subst_inst3,subst_cell,subst_digit]

theorem cyclic_at (p N s a b l : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hl : Γ ⊢[PRAAx] lt l s) :
    Γ ⊢[PRAAx] rem (diagonalSum p N (product p N s a b) l) p ≐
      rem (diagonalSum p N (product p N s b a) l) p := by
  have e := congrAp2 remF (fubini (Γ := Γ) crossed N N (pairT (args p N a b) l)) (.eqRefl p)
  refine Prf.eqTrans ?_ (e.eqTrans (Prf.eqSymm ?_))
  · refine rem_sum_congr _ _ _ _ _ (Common.pos_of_two_le hp) ?_
    ipra_enter [hi] with [hp,hl] using [subst_args,subst_product]
    ipra_rw [diagonal_at,crossed_row _ _ _ _ _ _ hp] using [subst_cell,subst_rowValue]
    exact rem_eq_of_eq_rem (Common.pos_of_two_le hp) (product_cell _ _ _ _ _ _ _ _ hp hl hi hi)
  · refine rem_sum_congr _ _ _ _ _ (Common.pos_of_two_le hp) ?_
    ipra_enter [hi] with [hp,hl] using [subst_args,subst_product]
    ipra_rw [diagonal_at,crossed_col _ _ _ _ _ _ hp] using [subst_cell,subst_rowValue]
    exact rem_eq_of_eq_rem (Common.pos_of_two_le hp) (product_cell _ _ _ _ _ _ _ _ hp hl hi hi)

#print axioms crossed_row
#print axioms crossed_col
#print axioms cyclic_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular
