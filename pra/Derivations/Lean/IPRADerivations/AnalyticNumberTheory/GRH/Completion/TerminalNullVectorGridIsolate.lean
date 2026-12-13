import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullVectorGridResidue

/-! Isolate one summand from a modular equality of two bounded sums. -/

set_option autoImplicit false
set_option maxHeartbeats 960000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.VectorGrid

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.ChineseRemainder (rem_eq_of_eq eq_add_quo_of_rem_eq
  rem_of_balanced_add rem_mul_right_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem isolate (f g : PTm 2) (x y N i M : PTm n)
    (hM : Γ ⊢[PRAAx] M ≐ succ (pred M)) (hi : Γ ⊢[PRAAx] lt i N)
    (before : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift i) ⟶
      rem (inst2 f (var 0) (Syn.shift x)) (Syn.shift M) ≐
      rem (inst2 g (var 0) (Syn.shift y)) (Syn.shift M)))
    (after : Γ ⊢[PRAAx] Fm.all (lt (Syn.shift i) (var 0) ⟶
      rem (inst2 f (var 0) (Syn.shift x)) (Syn.shift M) ≐
      rem (inst2 g (var 0) (Syn.shift y)) (Syn.shift M)))
    (e : Γ ⊢[PRAAx] rem (ap2 (sumF f) N x) M ≐ rem (ap2 (sumF g) N y) M) :
    Γ ⊢[PRAAx] rem (inst2 f i x) M ≐ rem (inst2 g i y) M := by
  have left := rem_sum_congr f g x y i hM before
  have middle : Γ ⊢[PRAAx] rem (ap2 (sumF f) (succ i) x) M ≐
      rem (ap2 (sumF g) (succ i) y) M := by
    refine rem_of_balanced_add hM (SumTactics.sum_split_of_le f hi).eqSymm
      (SumTactics.sum_split_of_le g hi).eqSymm ?_ e
    refine rem_sum_congr _ _ _ _ _ hM ?_
    ipra_enter [hj] with [after]
    ipra_scope j sh Δ shifting [i,x,y]
    ipra_rw [inst2_offB_pair,inst2_offB_pair]
    ipra_specialize after at (succ i' + j) as eq using [Syn.subst_subst, Syn.up_succ, Syn.inst_succ]
    exact eq.impE (le_add_right _ _)
  exact rem_of_balanced_add hM ((add_comm _ _).eqTrans (sum_succ' f i x).eqSymm)
    ((add_comm _ _).eqTrans (sum_succ' g i y).eqSymm) left middle

#print axioms isolate

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.VectorGrid
