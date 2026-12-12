import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborMetricCost

/-! Descending recursion for the raw class lengths. At distance j
from the top we already know the number of slots at that rank.
Sum the charges of those slots, add the prescribed floor and only
then compute the capacity for the rank below. Thus no cutoff is
chosen using a length that depends on that same cutoff. -/

set_option autoImplicit false
set_option maxHeartbeats 130000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborRankWeights.Program

open_ipra
open SpreadNeighborColumn (bound subst_bound)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def depth (A : Program) (i x : PTm n) := monus (inst1 A.height x) (succ i)

def cap (A : Program) (W : PTm 2) (L y : PTm n) :=
  inst1 A.params.limit y + ap2 (sumF W) L y

def allowance (A : Program) (W : PTm 2) (L y : PTm n) :=
  succ (bound (inst1 A.base.size y) (A.cap W L y))

def descendStep (A : Program) (W : PTm 2) : PTm 3 :=
  let x := var 2
  var 1 * A.allowance W (var 1) (pairT (A.depth (var 0) x) x)

def sweep (A : Program) (W : PTm 2) (seed : PTm 1) (j x : PTm n) :=
  ap2 (rec2 seed (A.descendStep W)) j x

def rawCount (A : Program) (W : PTm 2) (seed : PTm 1) (i x : PTm n) :=
  A.sweep W seed (A.depth i x) x

def scheduledLimit (A : Program) (W : PTm 2) (seed : PTm 1) : PTm 1 :=
  A.cap W (A.rawCount W seed (fstT (var 0)) (sndT (var 0))) (var 0)

def funded (A : Program) (W : PTm 2) (seed : PTm 1) : Program :=
  {A with params := {A.params with limit := A.scheduledLimit W seed}}

ipra_subst depth [subst_inst1]
ipra_subst cap [subst_inst1]
ipra_subst allowance [subst_bound,subst_cap,subst_inst1]
ipra_subst sweep
ipra_subst rawCount [subst_sweep,subst_depth]

theorem sweep_zero (A : Program) (W : PTm 2) (seed : PTm 1) (x : PTm n) :
    Γ ⊢[PRAAx] A.sweep W seed zero x ≐ inst1 seed x :=
  rec2_zero _ _ _

theorem sweep_step (A : Program) (W : PTm 2) (seed : PTm 1) (j x : PTm n) :
    let L := A.sweep W seed j x
    Γ ⊢[PRAAx] A.sweep W seed (succ j) x ≐ L * A.allowance W L (pairT (A.depth j x) x) := by
  intro L
  refine (rec2_succ seed (A.descendStep W) j x).eqTrans ?_
  simp only [descendStep,PTm.subst_mul,subst_allowance,subst_pairT,subst_depth,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]
  exact .eqRefl _

theorem limit_at_rank (A : Program) (W : PTm 2) (seed : PTm 1) (i x : PTm n) :
    Γ ⊢[PRAAx] inst1 (A.scheduledLimit W seed) (pairT i x) ≐
      A.cap W (A.rawCount W seed i x) (pairT i x) := by
  change Γ ⊢[PRAAx] Syn.subst ![pairT i x] (A.scheduledLimit W seed) ≐ _
  simp only [scheduledLimit,subst_cap,subst_rawCount,subst_fstT,subst_sndT,Syn.subst_var,Matrix.cons_val_zero]
  ipra_rw [fst_pair,snd_pair] using [subst_cap,subst_rawCount]

theorem depth_twice (A : Program) {j x : PTm n} (h : Γ ⊢[PRAAx] lt j (inst1 A.height x)) :
    Γ ⊢[PRAAx] A.depth (A.depth j x) x ≐ j :=
  (congrMonus (.eqRefl _) (Common.monus_succ_of_lt h).eqSymm).eqTrans
    (Common.monus_monus_of_le (le_of_lt h))

theorem allowance_at (A : Program) (W : PTm 2) (seed : PTm 1) {j x : PTm n}
    (h : Γ ⊢[PRAAx] lt j (inst1 A.height x)) :
    let y := pairT (A.depth j x) x
    Γ ⊢[PRAAx] (A.funded W seed).capacity y ≐ A.allowance W (A.sweep W seed j x) y := by
  intro y
  have g := A.limit_at_rank W seed (A.depth j x) x (Γ := Γ)
  unfold rawCount at g
  ipra_rw [A.depth_twice h] at g using [subst_sweep,subst_cap]
  change Γ ⊢[PRAAx] succ (bound (inst1 A.base.size y) (inst1 (A.scheduledLimit W seed) y)) ≐ _
  unfold allowance y
  ipra_rw [g] using [subst_bound]

#print axioms sweep_step
#print axioms allowance_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborRankWeights.Program
