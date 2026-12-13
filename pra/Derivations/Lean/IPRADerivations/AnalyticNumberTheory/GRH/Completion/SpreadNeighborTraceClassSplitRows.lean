import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSchedule
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassConductorRows

/-! For the computed split-prime schedule, the ordinary dimension reduction needs only the local maps and the native mass comparison at each rank. -/

set_option autoImplicit false
set_option maxHeartbeats 260000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitChart

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)} {p q i j k x y : PTm n}

open SpreadNeighborTraceFamily (Family)
open SpreadNeighborRankWeights (Program)
open SpreadNeighborCyclotomic (conductorLattice)
open SpreadNeighborSeries.Family.Regular (Structure)
open SpreadNeighborCoefficientCount (nativePayment)
open SpreadNeighborTraceReduction (level traceRows)

def wide (Y : Family) (F : PTm 1) := num 4*inst1 Y.places (sndT (var 0)) + F

theorem wide_at (Y : Family) (F : PTm 1) (i x : PTm n) :
    Γ ⊢[PRAAx] le (num 4*inst1 Y.places x) (inst1 (wide Y F) (pairT i x)) := by
  change Γ ⊢[PRAAx] le _ (Syn.subst ![pairT i x] (wide Y F))
  simp only [wide,PTm.subst_add,PTm.subst_mul,PTm.subst_num,subst_inst1,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero]
  ipra_rw [snd_pair] using [subst_inst1]
  exact le_add_right _ _

def splitRows (A : Program) (Y : Family) (X : PTm 1) (B : Structure) (R P seed : PTm 1) (F G : PTm 2)
    (E radius K : PTm 1) (x Δ a k s : PTm n) :=
  let Z := conductorLattice Y (level X)
  let T := A.ordinaryTableAt Z R P seed
  let J := (A.marked Z).compiledProgram Z R P seed F G
  Fm.all (lt (var 0) (Syn.shift s) ⟶
    let i := Syn.shift k+var 0
    J.localMaps Z.measured seed F G E i (Syn.shift x) ⋏
      nativePayment T Z.measured.compiled B radius K i (Syn.shift x) (Syn.shift Δ) (Syn.shift a))

theorem rows (A : Program) (Y : Family) (X W : PTm 1) (B : Structure)
    (R P seed : PTm 1) (F G : PTm 2) (E radius K : PTm 1) (x Δ a k s : PTm n)
    (e : Y.split = schedule X (wide Y W))
    (h : Γ ⊢[PRAAx] splitRows A Y X B R P seed F G E radius K x Δ a k s) :
    Γ ⊢[PRAAx] traceRows A Y (level X) B R P seed F G E radius K x Δ a k s := by
  refine .allI (.impI ?_)
  have u := h.allOpen.wk.impE Prf.hyp0
  refine .andI ?_ (.andI ?_ u)
  · rw [e]
    exact (stage_prime X (wide Y W) (Syn.shift k + var 0) (Syn.shift x)).andE₁
  · rw [e]
    exact le_trans (Common.succ_le_succ (wide_at Y W (Syn.shift k + var 0) (Syn.shift x)))
      (stage_prime X (wide Y W) (Syn.shift k + var 0) (Syn.shift x)).andE₂.andE₂

#print axioms rows

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitChart
