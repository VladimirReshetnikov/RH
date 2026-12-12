import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborBoxFilter

/-! Read the box enumeration in the coordinates of each
compact class. Its radius may depend on the class and rank. -/

set_option autoImplicit false
set_option maxHeartbeats 165000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborBox

open_ipra
open SpreadNeighborSquareShell (shell subst_shell)
open SpreadNeighborShellSampling (distinct separated)
open SpreadNeighborRankWeights (Program)
open SpreadNeighborCancellation (subst_equal)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def count (C : PTm 2) (radius dim : PTm 1) : PTm 2 :=
  let x := pairT (var 0) (var 1)
  size C (inst1 radius x) (inst1 dim (var 1)) x

def trial (C : PTm 2) (radius dim : PTm 1) : PTm 2 :=
  let R := inst1 radius (var 1)
  let N := inst1 dim (sndT (var 1))
  vector R N (word C R N (var 0) (var 1))

def ready (A : Program) (C : PTm 2) (radius : PTm 1) (y : PTm n) :=
  Fm.all (lt (var 0) (inst1 A.counts (Syn.shift y)) ⟶
    let x := pairT (var 0) (Syn.shift y)
    valid A.base.forms A.params.targets C (inst1 A.params.forms (Syn.shift y))
      (inst1 A.base.size (Syn.shift y)) (inst1 radius x) x)

theorem count_at (C : PTm 2) (radius dim : PTm 1) (t y : PTm n) :
    inst2 (count C radius dim) t y = size C (inst1 radius (pairT t y)) (inst1 dim y) (pairT t y) := by
  ipra_eval [count,subst_size,subst_inst1]

theorem trial_at (C : PTm 2) (radius dim : PTm 1) (r t y : PTm n) :
    let x := pairT t y
    let R := inst1 radius x
    let N := inst1 dim y
    Γ ⊢[PRAAx] inst2 (trial C radius dim) r x ≐ vector R N (word C R N r x) := by
  intro x R N
  unfold x R N
  ipra_eval [trial,subst_vector,subst_word,subst_inst1]

theorem listed {T V C : PTm 2} {dim radius : PTm 1} {M y t : PTm n}
    (h : Γ ⊢[PRAAx] valid T V C M (inst1 dim y) (inst1 radius (pairT t y)) (pairT t y)) :
    Γ ⊢[PRAAx] distinct T V (trial C radius dim) M (inst1 dim y)
      (inst2 (count C radius dim) t y) (pairT t y) := by
  rw [count_at]
  ipra_enter [hr] with [h] using [subst_size,subst_inst1,subst_valid]
  refine .andI ?_ ?_
  · ipra_rw [trial_at] using [subst_shell]
    exact hits h hr
  ipra_enter [hs,e] with [hr] using [subst_inst1,subst_equal,subst_size]
  ipra_rw [trial_at,trial_at] at e using [subst_equal]
  exact different hs hr e

theorem generated {A : Program} {C : PTm 2} {radius : PTm 1} {y : PTm n}
    (h : Γ ⊢[PRAAx] ready A C radius y) :
    Γ ⊢[PRAAx] separated A (trial C radius A.base.size) (count C radius A.base.size) y := by
  refine .allI (.impI ?_)
  exact listed (h.allOpen.wk.impE Prf.hyp0)

#print axioms generated

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborBox
