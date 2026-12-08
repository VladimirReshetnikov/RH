import IPRADerivations.AnalyticNumberTheory.GRH.Completion.ActualScheduleFamily

/-!
# The largest window of the concrete schedule

On the concrete schedule of `ActualScheduleAssembly` (cap program `cap`, slack program `extra`,
demand `D = demand cap extra`, final stage `T`, final demand `P`), the stage `t` works at the demand
`p_t = horizon D T P t x`, with `p_T = P` and `p_t = D(t, p_{t+1}, x)` for `t < T`. Its window is
`windowAt g (floorAt cap t p_t x) x`: the window of the argument floor

  `F_t = 32 · stepTail (cap(t ∸ 1, x)) (p_t + 2) + p_t`        (`scheduleFloor cap extra T P t x`).

This module shows that the floors decrease along the schedule, so that the stage zero has the
largest floor `F_0`, the largest window and the largest number of doublings. For the stage family
`stageGrid g₀` of a base grid `g₀` the largest window is, with `u₀/v₀` the shift and `b₀` the dyadic
denominator of `g₀` at the datum `x`,

  `firstWindow g₀ F_0 x = 2 ^ d₀ · b₀`,   `d₀ = baseDoublings g₀ F_0 x = 2 + ⌊2 F_0 v₀ / u₀⌋`.

Results (arbitrary terms, arbitrary context; the induction is quantifier-free induction on the
stage, inside the calculus):

* `floor_descends`: `F_{t+1} ≤ F_t` for `t < T`;
* `floor_below`: `F_t ≤ A` for every `t ≤ T`, if `F_0 ≤ A`;
* `tail_below`: the floor `32 · stepTail (cap(t, x)) (p_{t+1} + 2)` of the far-node guard of the
  stage `t < T` is at most `A`, if `F_0 ≤ A`;
* `window_stage`: `windowAt (stageGrid g₀) A x = firstWindow g₀ A x`;
* `stage_window_le`, `final_window_le`: the window of every stage `t < T` at the demand
  `D(t, p_{t+1}, x)`, and the window of the stage `T` at the demand `P`, are at most
  `firstWindow g₀ F_0 x`;
* `stage_guards`: `ActualScheduleWindow.gridGuards (stageGrid g₀) (32 · stepTail …) t x` at every
  stage `t < T` of the schedule, from `gridRoom g₀ F_0 x`: the two conditions `1 ≤ u₀` and
  `2 · 2 ^ d₀ · (b₀ · m₀) ≤ H₀!` on the base grid at the largest floor only.

Not proved here: `gridRoom g₀ F_0 x` is a hypothesis. Nothing else is assumed.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.BlockCoverFloor

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.Foundations.BackwardDemand (horizon subst_horizon horizon_step horizon_final)
open ActualScheduleClock (tail subst_tail demand)
open ActualScheduleFamily (at_stage baseDoublings doublings_stage grid_guards_stage stageGrid)
open ActualScheduleWindow
  (floorAt subst_floorAt floor_next floor_step gridGuards windowAt window_at window_mono windowProgram)
open PrimeRemainderDyadicCutoffBound (meshFactor)
open PrimeRemainderDyadicLaplaceQuadrature (Grid meshScale nodeDen)
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### The floors of the schedule -/

/-- The argument floor of the window of the stage `t` at its demand on the schedule that ends with
the demand `P` at the stage `T`. -/
def scheduleFloor (cap : PTm 2) (extra : PTm 3) (T P t x : PTm n) : PTm n :=
  floorAt cap t (horizon (demand cap extra) T P t x) x
ipra_subst scheduleFloor [subst_floorAt, subst_horizon]

/-- The floor depends on the demand only through its value. -/
theorem floor_demand_congr (cap : PTm 2) (t x : PTm n) {p p' : PTm n} (h : Γ ⊢[PRAAx] p ≐ p') :
    Γ ⊢[PRAAx] floorAt cap t p x ≐ floorAt cap t p' x := by
  unfold floorAt
  ipra_congr (num 32*tail cap (var 0) (var 1) (var 2)+var 1 : PTm 3) with
    [Prf.eqRefl (pred t), h, Prf.eqRefl x]

/-- The floor of the stage `t+1` is at most the floor of the stage `t < T`. -/
theorem floor_descends (cap : PTm 2) (extra : PTm 3) (T P t x : PTm n) (ht : Γ ⊢[PRAAx] lt t T) :
    Γ ⊢[PRAAx] le (scheduleFloor cap extra T P (succ t) x) (scheduleFloor cap extra T P t x) := by
  have step : Γ ⊢[PRAAx] le (floorAt cap (succ t) (horizon (demand cap extra) T P (succ t) x) x)
      (floorAt cap t (ap3 (demand cap extra) t (horizon (demand cap extra) T P (succ t) x) x) x) :=
    floor_step cap extra t (horizon (demand cap extra) T P (succ t) x) x
  have read : Γ ⊢[PRAAx]
      floorAt cap t (ap3 (demand cap extra) t (horizon (demand cap extra) T P (succ t) x) x) x ≐
        floorAt cap t (horizon (demand cap extra) T P t x) x :=
    floor_demand_congr cap t x (horizon_step (demand cap extra) T P t x ht).eqSymm
  exact le_congr (.eqRefl _) read step

/-- **The floors of the schedule are bounded by the floor of the stage zero.** -/
theorem floor_below (cap : PTm 2) (extra : PTm 3) (T P t x A : PTm n) (ht : Γ ⊢[PRAAx] le t T)
    (first : Γ ⊢[PRAAx] le (scheduleFloor cap extra T P zero x) A) :
    Γ ⊢[PRAAx] le (scheduleFloor cap extra T P t x) A := by
  let Φ : Fm PTm (n+1) :=
    le (scheduleFloor cap extra (Syn.shift T) (Syn.shift P) (var 0) (Syn.shift x)) (Syn.shift A)
  have atIndex : Γ ⊢[PRAAx] Φ.subst (Syn.inst t) := by
    refine qfIndAtMost ht (le_QF _ _) ?_ ?_
    · ipra_ind_simp [Φ, subst_le, subst_scheduleFloor, Syn.subst_inst_shift]
      exact first
    · ipra_ind_simp [Φ, subst_le, subst_scheduleFloor, subst_repl_shift]
      exact .impI (le_trans
        (floor_descends cap extra (Syn.shift T) (Syn.shift P) (var 0) (Syn.shift x) Prf.hyp0)
        Prf.hyp1)
  simpa only [Φ, subst_le, subst_scheduleFloor, Syn.subst_var, Syn.inst_zero,
    Syn.subst_inst_shift] using atIndex

/-- At the stage `T` the floor is the floor of the final demand `P`. -/
theorem floor_final (cap : PTm 2) (extra : PTm 3) (T P x : PTm n) :
    Γ ⊢[PRAAx] scheduleFloor cap extra T P T x ≐ floorAt cap T P x :=
  floor_demand_congr cap T x (horizon_final (demand cap extra) T P x)

/-- The floor of the far-node guard of the stage `t < T` is below every bound of the floor of the
stage zero. -/
theorem tail_below (cap : PTm 2) (extra : PTm 3) (T P t x A : PTm n) (ht : Γ ⊢[PRAAx] lt t T)
    (first : Γ ⊢[PRAAx] le (scheduleFloor cap extra T P zero x) A) :
    Γ ⊢[PRAAx] le (num 32*tail cap t (horizon (demand cap extra) T P (succ t) x) x) A := by
  let k := horizon (demand cap extra) T P (succ t) x
  have index : Γ ⊢[PRAAx] le (succ t) T := ht
  have next : Γ ⊢[PRAAx] le (floorAt cap (succ t) k x) A :=
    floor_below cap extra T P (succ t) x A index first
  have inside : Γ ⊢[PRAAx] le (num 32*tail cap t k x) (floorAt cap (succ t) k x) :=
    le_congr (.eqRefl _) (floor_next cap t k x).eqSymm (le_add_right (num 32*tail cap t k x) k)
  exact le_trans inside next

/-! ### The largest window -/

ipra_subst baseDoublings [subst_scalarAt]

/-- The number of doublings is nondecreasing in the argument floor. -/
theorem base_doublings_mono (g₀ : Grid) (A A' x : PTm n) (h : Γ ⊢[PRAAx] le A A') :
    Γ ⊢[PRAAx] le (baseDoublings g₀ A x) (baseDoublings g₀ A' x) :=
  add_le_add_left two
    (Division.quo_mono (.eqRefl _) (mul_le_mul_right _ (mul_le_mul_left two h)))

/-- The window of the argument floor `A`, written with the base grid: `2 ^ (baseDoublings) · b₀`. -/
def firstWindow (g₀ : Grid) (A x : PTm n) : PTm n := pw two (baseDoublings g₀ A x)*nodeDen g₀ x
ipra_subst firstWindow [nodeDen, subst_scalarAt]

/-- The window of the stage family is the window of the base grid. -/
theorem window_stage (g₀ : Grid) (A x : PTm n) :
    Γ ⊢[PRAAx] windowAt (stageGrid g₀) A x ≐ firstWindow g₀ A x :=
  congrMul (congrAp2 powF (doublings_stage g₀ A x) (.eqRefl two))
    (congrAp2 powF (at_stage g₀.gridClock zero x) (.eqRefl two))

/-- The window of every stage `t ≤ T` at its demand on the schedule is at most the window of the
floor of the stage zero. -/
theorem schedule_window_le (g₀ : Grid) (cap : PTm 2) (extra : PTm 3) (T P t x : PTm n)
    (ht : Γ ⊢[PRAAx] le t T) :
    Γ ⊢[PRAAx] le
      (inst3 (windowProgram (stageGrid g₀) cap) t (horizon (demand cap extra) T P t x) x)
      (firstWindow g₀ (scheduleFloor cap extra T P zero x) x) := by
  rw [window_at]
  have floors : Γ ⊢[PRAAx] le (floorAt cap t (horizon (demand cap extra) T P t x) x)
      (scheduleFloor cap extra T P zero x) :=
    floor_below cap extra T P t x (scheduleFloor cap extra T P zero x) ht (le_refl _)
  exact le_congr (.eqRefl _) (window_stage g₀ (scheduleFloor cap extra T P zero x) x)
    (window_mono (stageGrid g₀) _ _ x floors)

/-- The window of the stage `t < T` at the demand `D(t, p_{t+1}, x)`. -/
theorem stage_window_le (g₀ : Grid) (cap : PTm 2) (extra : PTm 3) (T P t x : PTm n)
    (ht : Γ ⊢[PRAAx] lt t T) :
    Γ ⊢[PRAAx] le
      (inst3 (windowProgram (stageGrid g₀) cap) t
        (ap3 (demand cap extra) t (horizon (demand cap extra) T P (succ t) x) x) x)
      (firstWindow g₀ (scheduleFloor cap extra T P zero x) x) :=
  le_congr
    (congrInst3 (windowProgram (stageGrid g₀) cap) (.eqRefl t)
      (horizon_step (demand cap extra) T P t x ht) (.eqRefl x))
    (.eqRefl _) (schedule_window_le g₀ cap extra T P t x (le_of_lt ht))

/-- The window of the stage `T` at the final demand `P`. -/
theorem final_window_le (g₀ : Grid) (cap : PTm 2) (extra : PTm 3) (T P x : PTm n) :
    Γ ⊢[PRAAx] le (inst3 (windowProgram (stageGrid g₀) cap) T P x)
      (firstWindow g₀ (scheduleFloor cap extra T P zero x) x) :=
  le_congr
    (congrInst3 (windowProgram (stageGrid g₀) cap) (.eqRefl T)
      (horizon_final (demand cap extra) T P x) (.eqRefl x))
    (.eqRefl _) (schedule_window_le g₀ cap extra T P T x (le_refl T))

/-! ### The guards on the grid -/

/-- The two conditions on the base grid at the argument floor `A`: the shift is positive, and the
factorial horizon exceeds the mesh point of the node `firstWindow g₀ A x`:
`1 ≤ u₀` and `2 · 2 ^ (baseDoublings g₀ A x) · (b₀ · m₀) ≤ H₀!`. -/
def gridRoom (g₀ : Grid) (A x : PTm n) : Fm PTm n :=
  le one (scalarAt g₀.shiftNumerator x) ⋏
    le (two*(pw two (baseDoublings g₀ A x)*(nodeDen g₀ x*meshScale g₀ x)))
      (fact (scalarAt g₀.source.horizon x))
ipra_subst gridRoom [nodeDen, meshScale, meshFactor, subst_scalarAt]

/-- The guards of the window schedule at the stage `t < T` of the schedule, from the two conditions
on the base grid at the floor of the stage zero. -/
theorem stage_guards (g₀ : Grid) (cap : PTm 2) (extra : PTm 3) (T P t x : PTm n)
    (ht : Γ ⊢[PRAAx] lt t T)
    (room : Γ ⊢[PRAAx] gridRoom g₀ (scheduleFloor cap extra T P zero x) x) :
    Γ ⊢[PRAAx] gridGuards (stageGrid g₀)
      (num 32*tail cap t (horizon (demand cap extra) T P (succ t) x) x) t x := by
  let A₀ := scheduleFloor cap extra T P zero x
  let A := num 32*tail cap t (horizon (demand cap extra) T P (succ t) x) x
  have below : Γ ⊢[PRAAx] le A A₀ := tail_below cap extra T P t x A₀ ht (le_refl _)
  have powers : Γ ⊢[PRAAx] le (pw two (baseDoublings g₀ A x)) (pw two (baseDoublings g₀ A₀ x)) :=
    pw_le_pw_exp Common.one_le_two (base_doublings_mono g₀ A A₀ x below)
  have large : Γ ⊢[PRAAx] le (two*(pw two (baseDoublings g₀ A₀ x)*(nodeDen g₀ x*meshScale g₀ x)))
      (fact (scalarAt g₀.source.horizon x)) := room.andE₂
  exact grid_guards_stage g₀ A t x room.andE₁
    (le_trans (mul_le_mul_left two (mul_le_mul_right _ powers)) large)

#print axioms floor_below
#print axioms stage_window_le
#print axioms final_window_le
#print axioms stage_guards

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.BlockCoverFloor
