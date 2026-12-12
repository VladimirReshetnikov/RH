import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitStepSum

/-! The trace pairing is linear in the translated columns.
The matrix in the other argument is arbitrary. Thus the same
proof applies to the defining functional and to every dual
matrix after conjugation. -/

set_option autoImplicit false
set_option maxHeartbeats 210000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit

open_ipra exports
open SpreadSingular
open LeanProofs.IPRA.Analysis.GaussianRationalPermutationSum
  (contract subst_contract boundedRange inverseLaw subst_boundedRange subst_inverseLaw)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def columnSteps (p N l w u v j : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    column (Syn.shift p) (Syn.shift N) (Syn.shift w) (Syn.shift l) (var 0) ≐
      step (Syn.shift p) (Syn.shift N)
        (column (Syn.shift p) (Syn.shift N) (Syn.shift u) (Syn.shift l) (var 0))
        (column (Syn.shift p) (Syn.shift N) (Syn.shift v) (Syn.shift l) (var 0)) (Syn.shift j))

def matrixSteps (p N s w u v j : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift s) ⟶
    columnSteps (Syn.shift p) (Syn.shift N) (var 0) (Syn.shift w)
      (Syn.shift u) (Syn.shift v) (Syn.shift j))

ipra_subst columnSteps [Syn.subst_shift,Syn.shift_subst]
ipra_subst matrixSteps [Syn.subst_shift,Syn.shift_subst]

theorem diagonal_step (p N s a w u v l j : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hl : Γ ⊢[PRAAx] lt l s)
    (h : Γ ⊢[PRAAx] columnSteps p N l w u v j) :
    Γ ⊢[PRAAx] rem (diagonalSum p N (product p N s a w) l) p ≐
      rem (diagonalSum p N (product p N s a u) l + j * diagonalSum p N (product p N s a v) l) p := by
  refine sum_step diagonalEntry _ _ _ _ _ _ hp ?_
  ipra_enter [hi] with [hp,hl] using [subst_product,SpreadKrylov.subst_args]
  ipra_rw [diagonal_at,diagonal_at,diagonal_at] using [subst_cell,subst_inst2]
  exact product_step _ _ _ _ _ _ _ _ _ _ hp hl hi (h.allOpen.wk.impE hi)

theorem trace_step (p N s a w u v j : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (h : Γ ⊢[PRAAx] matrixSteps p N s w u v j) :
    Γ ⊢[PRAAx] tracePair p N s a w ≐
      rem (tracePair p N s a u + j * tracePair p N s a v) p := by
  refine Prf.eqTrans ?_ (rem_step _ _ _ _ hp).eqSymm
  refine sum_step traceBody _ _ _ _ _ _ hp ?_
  ipra_enter [hl] with [hp] using [subst_product]
  ipra_rw [trace_at,trace_at,trace_at] using [subst_diagonalSum,subst_inst2]
  exact diagonal_step _ _ _ _ _ _ _ _ _ hp hl (h.allOpen.wk.impE hl)

#print axioms diagonal_step
#print axioms trace_step

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit
