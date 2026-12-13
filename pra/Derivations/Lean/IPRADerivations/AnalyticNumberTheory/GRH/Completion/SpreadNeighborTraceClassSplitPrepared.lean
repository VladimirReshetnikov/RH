import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitInstall

/-! With the chosen split prime and chart, the ordinary row test consists of the reduced mark checks and the native weighted comparison. The lower rank can be any positive integer. -/

set_option autoImplicit false
set_option maxHeartbeats 250000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitChart

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)} {p q i j k x y : PTm n}

open SpreadNeighborTraceFamily (Family)
open SpreadNeighborRankWeights (Program)
open SpreadNeighborRankWeights.Program (integralChart)
open SpreadNeighborCyclotomic (conductorLattice)
open SpreadNeighborSeries.Family.Regular (Structure)
open SpreadNeighborCoefficientCount (nativePayment)
open SpreadNeighborTraceReduction (level traceRows level_guards ordinary_lower)
open FinalLevelPlaceCount (fullCount)
open Totient (phi)
variable (A : Program) (Y : Family) (X : PTm 1) (H : PTm 2) (R P seed : PTm 1) (F G : PTm 2)

def prepared (B : Structure) (E radius K : PTm 1) (x Δ a k s : PTm n) :=
  let Z := conductorLattice Y (level X)
  let D := install A Y X H R P seed F G
  let T := D.ordinaryTableAt Z R P seed
  let J := program D Y X R P seed F G
  Fm.all (lt (var 0) (Syn.shift s) ⟶
    let i := Syn.shift k+var 0
    reducedMaps Y (level X) J H seed F G E i (Syn.shift x) ⋏
      nativePayment T Z.measured.compiled B radius K i (Syn.shift x) (Syn.shift Δ) (Syn.shift a))

theorem trace_rows (W : PTm 1) (B : Structure) (E radius K : PTm 1) (x Δ a k s : PTm n)
    (e : Y.split = schedule X (wide Y W))
    (hk : Γ ⊢[PRAAx] le one k)
    (count : Γ ⊢[PRAAx] inst1 Y.places x ≐ fullCount (num 18480) (inst1 X x))
    (h : Γ ⊢[PRAAx] prepared A Y X H R P seed F G B E radius K x Δ a k s) :
    Γ ⊢[PRAAx] traceRows (install A Y X H R P seed F G) Y (level X) B R P seed F G E radius K x Δ a k s := by
  refine rows _ _ _ W _ _ _ _ _ _ _ _ _ _ _ _ _ _ e ?_
  have degree := count.eqTrans (level_guards X x).andE₂.andE₂
  ipra_enter [hi] with [hk,degree] using [subst_inst1,phi]
  have c := degree.eqTrans (level_guards X (Syn.shift x)).andE₂.andE₂.eqSymm
  have u := h.allOpen.wk.impE hi
  refine .andI (stage_maps A Y X H R P seed F G E _ _ (le_trans hk (le_add_right _ _)) c ?_ ?_ u.andE₁) u.andE₂
  · rw [e]
    exact (stage_prime X (wide Y W) _ _).andE₁
  · rw [e]
    exact (stage_prime X (wide Y W) _ _).andE₂.andE₁

#print axioms trace_rows

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitChart
