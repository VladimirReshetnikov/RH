import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitPrepared
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborOrdinaryCredit

/-! Recover the marked rows directly from reduced maps and a quarter of the main term. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitChart

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)} {p q i j k x y : PTm n}

open SpreadNeighborTraceFamily (Family)
open SpreadNeighborRankWeights (Program)
open SpreadNeighborRankWeights.Program (integralChart)
open SpreadNeighborCyclotomic (conductorLattice)
open SpreadNeighborCoefficientCount (quarter quarter_density)
open SpreadNeighborTraceReduction (level lattice_guard level_guards)
open FinalLevelPlaceCount (fullCount)
open Totient (phi)
variable (A : Program) (Y : Family) (X : PTm 1) (H : PTm 2) (R P seed : PTm 1) (F G : PTm 2)

def funded (E radius : PTm 1) (x Δ a k s : PTm n) :=
  let Z := conductorLattice Y (level X)
  let D := install A Y X H R P seed F G
  let T := D.ordinaryTableAt Z R P seed
  let J := program D Y X R P seed F G
  Fm.all (lt (var 0) (Syn.shift s) ⟶
    let i := Syn.shift k+var 0
    reducedMaps Y (level X) J H seed F G E i (Syn.shift x) ⋏
      quarter T Z.measured.compiled radius i (Syn.shift x) (Syn.shift Δ) (Syn.shift a))

theorem box_of_funded (W : PTm 1) (E radius : PTm 1) (x Δ a k s : PTm n)
    (e : Y.split = schedule X (wide Y W))
    (hk : Γ ⊢[PRAAx] le one k)
    (count : Γ ⊢[PRAAx] inst1 Y.places x ≐ fullCount (num 18480) (inst1 X x))
    (hf : Γ ⊢[PRAAx] le one (inst1 Y.places x))
    (hd : Γ ⊢[PRAAx] le one Δ)
    (h : Γ ⊢[PRAAx] funded A Y X H R P seed F G E radius x Δ a k s) :
    let D := install A Y X H R P seed F G
    let Z := conductorLattice Y (level X)
    Γ ⊢[PRAAx] (D.marked Z).boxRows Z R P seed F G E radius x Δ a k s := by
  intro D Z
  have degree := count.eqTrans (level_guards X x).andE₂.andE₂
  ipra_enter [hi] with [hk,degree,hf,hd] using [subst_inst1,phi]
  let i := Syn.shift k+var 0
  let Γ' := lt (var 0) (Syn.shift s) :: Γ.map Fm.shift
  ipra_obtain ⟨hq,base,size⟩ := level_guards (Γ := Γ') X (Syn.shift x)
  have c := degree.eqTrans size.eqSymm
  have u := h.allOpen.wk.impE hi
  have stage := stage_prime (Γ := Γ') X (wide Y W) i (Syn.shift x)
  rw [← e] at stage
  have room := le_trans (Common.succ_le_succ (wide_at Y W i (Syn.shift x))) stage.andE₂.andE₂
  have good := lattice_guard Y (level X) _ hq base degree stage.andE₁ room
  have maps := stage_maps A Y X H R P seed F G E i (Syn.shift x)
    (le_trans hk (le_add_right _ _)) c stage.andE₁ stage.andE₂.andE₁ u.andE₁
  have pay := quarter_density (D.ordinaryTableAt Z R P seed) Z.measured.compiled radius
    rfl rfl rfl i (Syn.shift x) _ _ hf hd u.andE₂
  exact .andI stage.andE₁ (.andI room (.andI good (.andI maps pay)))

#print axioms box_of_funded

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitChart
