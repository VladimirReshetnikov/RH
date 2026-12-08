import IPRADerivations.AnalyticNumberTheory.GRH.Completion.ActualLaplaceFarNode
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.ActualScheduleClock

/-!
# A concrete window schedule and the far-node guard of the actual Laplace continuation

`ActualLaplaceIteration.actualStageBody` asks, at a stage `t` and a demand `k` of the stage `t+1`,
with `p = D(t,k,x)`, `N = Nw(t,p,x)`, `M = Nw(t+1,k,x)` and the stage datum `y = (t,x)`, for

  `M ≤ N`   and   `farNode g M y (32 · stepTail B (k+2))`,

the second being the statement that the Taylor argument `(u/v) · log(n_M/b)` of the node `M` is
at least `32 τ`, `τ = stepTail B (k+2)`. This module defines a window program for the demand and
cap schedule of `ActualScheduleClock` and proves both.

The window is defined from the shift `u₀/v₀` and the dyadic denominator `b₀` of the grid at the
stage zero. For an argument floor `A`:

  `doublings g A x = 2 + ⌊2 A v₀ / u₀⌋`,   `windowAt g A x = 2^(doublings g A x) · b₀`,

so that the node `windowAt g A x` lies `doublings g A x` doublings to the right of the base point
and `2 A v₀ + u₀ ≤ u₀ · doublings g A x`. The window of the stage `s` at the demand `k` is the
window of the floor `32 · stepTail (cap(s ∸ 1, x)) (k+2) + k` (`floorAt`, `windowProgram`): the
first summand is the floor that the far-node guard of the stage `s ∸ 1` needs, and the summand `k`
makes the floor of the stage `t` at the demand `p` at least `p`, which is at least the floor of the
stage `t+1` at the demand `k` by `ActualScheduleClock.demand_lower`.

* `window_mono`: the window is nondecreasing in the floor;
* `window_guard`: `M ≤ N`, with no hypothesis;
* `far_node_window`: `farNode g M (t,x) A` for every `M ≥ windowAt g A x`, under `sourceReady` at
  the stage datum and `gridGuards g A t x`;
* `scheduled_far_node`: the far-node guard of the stage `t` at the window of the schedule.

Not proved here: `gridGuards g A t x`, three conditions on the grid `g` at the stage `t`, used at
`A = 32 · stepTail (cap(t,x)) (k+2)`:

* `stageFree g t x`: the grid clock, the shift numerator and the shift denominator have the same
  value at the stage datum `(t,x)` as at `(0,x)` (the nodes and the Taylor arguments do not move
  with the stage; only the kernel does);
* `1 ≤ u`: the shift is positive;
* `2 · 2^(doublings g A x) · (b · m) ≤ H!`: the factorial horizon of the harmonic logarithm
  exceeds the mesh point of the node `windowAt g A x`.

The last condition bounds the floor `A`, hence the demand `k`, in terms of the horizon of the
grid at `(t,x)`: for a fixed grid it holds only for the finitely many demands that the horizon
covers.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.ActualScheduleWindow

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.Products (fact)
open ActualLaplaceFloor (farNode)
open ActualLaplaceFarNode (far_node_of_doublings)
open ActualScheduleClock (tail subst_tail demand demand_lower)
open PrimeRemainderDyadicLaplaceQuadrature (Grid meshScale nodeDen nodeNum sourceReady)
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### The window of an argument floor -/

/-- The number of doublings of the base point that pays the argument floor `A` at the shift of
the stage zero: `2 + ⌊2 A v₀ / u₀⌋`. The divisor is written `succ (pred u₀)`. -/
def doublings (g : Grid) (A x : PTm n) : PTm n :=
  two+quo (two*A*scalarAt g.shiftDenominator (pairT zero x))
    (succ (pred (scalarAt g.shiftNumerator (pairT zero x))))
ipra_subst doublings [subst_scalarAt]

/-- The node index `2^(doublings) · b₀`. -/
def windowAt (g : Grid) (A x : PTm n) : PTm n := pw two (doublings g A x)*nodeDen g (pairT zero x)
ipra_subst windowAt [nodeDen,subst_scalarAt]

/-- The window is nondecreasing in the argument floor. -/
theorem window_mono (g : Grid) (A A' x : PTm n) (h : Γ ⊢[PRAAx] le A A') :
    Γ ⊢[PRAAx] le (windowAt g A x) (windowAt g A' x) :=
  mul_le_mul_right _ (pw_le_pw_exp Common.one_le_two
    (add_le_add_left two (Division.quo_mono (.eqRefl _) (mul_le_mul_right _ (mul_le_mul_left two h)))))

/-! ### The window program of the schedule -/

/-- The argument floor of the window of the stage `s` at the demand `k`. -/
def floorAt (cap : PTm 2) (s k x : PTm n) : PTm n := num 32*tail cap (pred s) k x+k
ipra_subst floorAt [subst_tail]

/-- The window in the variables `(stage, demand, datum)`. -/
def windowProgram (g : Grid) (cap : PTm 2) : PTm 3 := windowAt g (floorAt cap (var 0) (var 1) (var 2)) (var 2)

theorem window_at (g : Grid) (cap : PTm 2) (s k x : PTm n) :
    inst3 (windowProgram g cap) s k x = windowAt g (floorAt cap s k x) x := by
  show Syn.subst ![s,k,x] (windowProgram g cap) = _
  simp [windowProgram]

/-- The floor of the stage `t+1` is `32 τ + k` with the tail exponent `τ` of the stage `t`. -/
theorem floor_next (cap : PTm 2) (t k x : PTm n) :
    Γ ⊢[PRAAx] floorAt cap (succ t) k x ≐ num 32*tail cap t k x+k := by
  unfold floorAt
  ipra_congr (num 32*tail cap (var 0) (var 1) (var 2)+var 1 : PTm 3) with
    [pred_succ t, Prf.eqRefl k, Prf.eqRefl x]

/-- The floor of the stage `t+1` at the demand `k` is at most the floor of the stage `t` at the
demand `D(t,k,x)`. -/
theorem floor_step (cap : PTm 2) (extra : PTm 3) (t k x : PTm n) :
    Γ ⊢[PRAAx] le (floorAt cap (succ t) k x) (floorAt cap t (ap3 (demand cap extra) t k x) x) := by
  have above : Γ ⊢[PRAAx] le (ap3 (demand cap extra) t k x) (floorAt cap t (ap3 (demand cap extra) t k x) x) :=
    le_add_left _ _
  exact le_congr (floor_next cap t k x).eqSymm (.eqRefl _) (le_trans (demand_lower cap extra t k x) above)

/-- The window guard `M ≤ N` of the stage `t`. -/
theorem window_guard (g : Grid) (cap : PTm 2) (extra : PTm 3) (t k x : PTm n) :
    Γ ⊢[PRAAx] le (inst3 (windowProgram g cap) (succ t) k x)
      (inst3 (windowProgram g cap) t (ap3 (demand cap extra) t k x) x) := by
  rw [window_at,window_at]
  exact window_mono g _ _ x (floor_step cap extra t k x)

/-! ### The far-node guard -/

/-- The grid clock and the shift do not move with the stage. -/
def stageFree (g : Grid) (t x : PTm n) : Fm PTm n :=
  (scalarAt g.gridClock (pairT t x) ≐ scalarAt g.gridClock (pairT zero x)) ⋏
  (scalarAt g.shiftNumerator (pairT t x) ≐ scalarAt g.shiftNumerator (pairT zero x)) ⋏
  (scalarAt g.shiftDenominator (pairT t x) ≐ scalarAt g.shiftDenominator (pairT zero x))

/-- The conditions on the grid at the stage `t` for the argument floor `A`: the nodes and the
shift do not move with the stage, the shift is positive, and the factorial horizon exceeds the
mesh point of the node `windowAt g A x`. -/
def gridGuards (g : Grid) (A t x : PTm n) : Fm PTm n :=
  stageFree g t x ⋏ le one (scalarAt g.shiftNumerator (pairT t x)) ⋏
  le (two*(pw two (doublings g A x)*(nodeDen g (pairT t x)*meshScale g (pairT t x))))
    (fact (scalarAt g.source.horizon (pairT t x)))

/-- `succ (pred a) = a` for `a ≥ 1`. -/
theorem succ_pred {a : PTm n} (h : Γ ⊢[PRAAx] le one a) : Γ ⊢[PRAAx] succ (pred a) ≐ a := by
  have split : Γ ⊢[PRAAx] a ≐ succ (monus a one) := (eq_add_of_le h).eqTrans (by ipra_ring)
  exact (congrSucc ((congrPred split).eqTrans (pred_succ _))).eqTrans split.eqSymm

/-- The Taylor argument of every node `M ≥ windowAt g A x` at the stage datum `(t,x)` is at least
`A`. -/
theorem far_node_window (g : Grid) (A M t x : PTm n)
    (hs : Γ ⊢[PRAAx] sourceReady g (pairT t x))
    (guards : Γ ⊢[PRAAx] gridGuards g A t x)
    (cover : Γ ⊢[PRAAx] le (windowAt g A x) M) :
    Γ ⊢[PRAAx] farNode g M (pairT t x) A := by
  let y := pairT t x
  let y₀ := pairT zero x
  let u := scalarAt g.shiftNumerator y
  let v := scalarAt g.shiftDenominator y
  let u₀ := scalarAt g.shiftNumerator y₀
  let v₀ := scalarAt g.shiftDenominator y₀
  let U := succ (pred u₀)
  let q := quo (two*A*v₀) U
  have free := guards.andE₁
  have pos : Γ ⊢[PRAAx] le one u := guards.andE₂.andE₁
  have large := guards.andE₂.andE₂
  have hclock : Γ ⊢[PRAAx] scalarAt g.gridClock y ≐ scalarAt g.gridClock y₀ := free.andE₁
  have hu : Γ ⊢[PRAAx] u ≐ u₀ := free.andE₂.andE₁
  have hv : Γ ⊢[PRAAx] v ≐ v₀ := free.andE₂.andE₂
  have hden : Γ ⊢[PRAAx] nodeDen g y ≐ nodeDen g y₀ := congrAp2 powF hclock (.eqRefl two)
  have hU : Γ ⊢[PRAAx] u ≐ U := hu.eqTrans (succ_pred (le_congr (.eqRefl _) hu pos)).eqSymm
  have strict : Γ ⊢[PRAAx] lt (two*A*v₀) (U*succ q) := Division.lt_mul_succ_quo (.eqRefl _)
  have core : Γ ⊢[PRAAx] le (two*A*v₀+U) (U*(two+q)) :=
    le_congr (.eqRefl _) (by ipra_ring) (add_le_add₂ (le_of_lt strict) (le_refl U))
  have count : Γ ⊢[PRAAx] le (two*A*v+u) (u*doublings g A x) :=
    le_congr (congrAdd (congrMul (.eqRefl _) hv.eqSymm) hU.eqSymm) (congrMul hU.eqSymm (.eqRefl _)) core
  have inside : Γ ⊢[PRAAx] le (pw two (doublings g A x)*nodeDen g y) (windowAt g A x) :=
    le_congr (congrMul (.eqRefl _) hden.eqSymm) (.eqRefl _) (le_refl _)
  have node : Γ ⊢[PRAAx] le M (nodeNum g M y) :=
    le_congr (.eqRefl _) (by unfold nodeNum; ipra_ring) (le_add_right M (nodeDen g y+scalarAt g.offset y))
  exact far_node_of_doublings g M y A (doublings g A x) hs (le_trans inside (le_trans cover node)) large count

/-- The far-node guard of the stage `t` at the window of the stage `t+1`, for the tail exponent
`τ = stepTail (cap(t,x)) (k+2)`. -/
theorem scheduled_far_node (g : Grid) (cap : PTm 2) (t k x : PTm n)
    (hs : Γ ⊢[PRAAx] sourceReady g (pairT t x))
    (guards : Γ ⊢[PRAAx] gridGuards g (num 32*tail cap t k x) t x) :
    Γ ⊢[PRAAx] farNode g (inst3 (windowProgram g cap) (succ t) k x) (pairT t x) (num 32*tail cap t k x) := by
  rw [window_at]
  refine far_node_window g _ _ t x hs guards (window_mono g _ _ x ?_)
  exact le_congr (.eqRefl _) (floor_next cap t k x).eqSymm (le_add_right _ k)

#print axioms window_guard
#print axioms far_node_window
#print axioms scheduled_far_node

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.ActualScheduleWindow
