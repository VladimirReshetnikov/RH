import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborBoxTrials

/-! Count all words in the specified box whose quadratic trace
values hit the targets. Integrality and uniqueness are automatic.
The trace equations are the only tests in this count. -/

set_option autoImplicit false
set_option maxHeartbeats 145000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborBox

open_ipra
open SpreadNeighborSquareShell (shell subst_value subst_shell)
open SpreadNeighborShellCheck (traceBody trace_at matched)
open SpreadNeighborRankWeights (Program)
open SpreadNeighborShellSampling (separated)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def cost (T V : PTm 2) (M N R w x : PTm n) :=
  ap2 (sumF (traceBody T V)) M (pairT N (pairT (vector R N w) x))

def check (A : Program) (radius : PTm 1) : PTm 2 :=
  let u := var 1
  let y := sndT u
  cost A.base.forms A.params.targets (inst1 A.params.forms y)
    (inst1 A.base.size y) (inst1 radius u) (var 0) u

ipra_subst cost [subst_vector]

theorem check_at (A : Program) (radius : PTm 1) (t w y : PTm n) :
    Γ ⊢[PRAAx] inst2 (check A radius) w (pairT t y) ≐
      cost A.base.forms A.params.targets (inst1 A.params.forms y)
        (inst1 A.base.size y) (inst1 radius (pairT t y)) w (pairT t y) := by
  ipra_eval [check,subst_cost,subst_inst1]

variable {T V : PTm 2} {M N R w x : PTm n}

theorem sound (e : Γ ⊢[PRAAx] cost T V M N R w x ≐ zero) :
    Γ ⊢[PRAAx] shell T V M N (vector R N w) x := by
  refine .andI (integral_vector _ _ _) ?_
  ipra_enter [hj] with [e] using [subst_cost,subst_value,subst_vector]
  exact Common.eq_of_eqb_compl_zero ((trace_at _ _ _ _ _ _).eqSymm.eqTrans
    (sum_zero_elim _ e hj))

theorem complete (h : Γ ⊢[PRAAx] shell T V M N (vector R N w) x) :
    Γ ⊢[PRAAx] cost T V M N R w x ≐ zero := by
  apply sum_zero_of_bounded
  ipra_enter [hj] with [h] using [subst_shell,subst_vector]
  exact (trace_at _ _ _ _ _ _).eqTrans (matched (SpreadNeighborSquareShell.component h hj))

theorem all_words (A : Program) (radius : PTm 1) (t y : PTm n) :
    Γ ⊢[PRAAx] valid A.base.forms A.params.targets (check A radius)
      (inst1 A.params.forms y) (inst1 A.base.size y) (inst1 radius (pairT t y)) (pairT t y) := by
  ipra_enter [_hw,e] using [subst_shell,subst_vector,subst_inst1]
  exact sound ((check_at _ _ _ _ _).eqSymm.eqTrans e)

theorem separated_box (A : Program) (radius : PTm 1) (y : PTm n) :
    let C := check A radius
    Γ ⊢[PRAAx] separated A (trial C radius A.base.size) (count C radius A.base.size) y := by
  intro C
  refine generated (.allI (.impI ?_))
  exact all_words _ _ _ _

#print axioms complete
#print axioms separated_box

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborBox
