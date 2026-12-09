import IPRADerivations.AnalyticNumberTheory.GRH.Completion.AnchoredChainGrid

/-!
# The arguments of the anchored quadrature: the far node and the half-argument bound

Notation of `AnchoredChainGrid`: the base grid `g` at the datum `x` has the dyadic clock `v`, the
denominator `b = 2^v`, the offset `o`, the log clock `p`, the mesh `m = 4 · 2^(p∸v)`, the harmonic
horizon `H`, the shift `u/v'`; the anchor is `2^r b`, and the anchored grid `g' = anchorGrid g r`
has the denominator `b' = 2^r b`, the offset `o' = (b + o) ∸ 2^r b` and the mesh
`m' = 4 · 2^(p∸(v+r))`. Its Taylor arguments are `a'_i = (u/v') · logPoint(n_i, 2^r b, m', H)`,
measured from the anchor.

Proved here, as object derivations for free terms:

* `anchor_mesh`: `b' · m' = b · m` (both are `4 · 2^p`) under `sourceReady g x` and `v + r ≤ p`;
  the mesh point of a node, hence the horizon condition, does not move with the anchor;
* `far_node_anchored`: the copy of `ActualLaplaceFarNode.far_node_of_doublings` for the anchored
  grid: `farNode g' M x A` (the anchored argument of the node `M` is at least `A`) when the node
  lies `k` doublings to the right of the anchor (`2^k · 2^r b ≤ n_M`), `2 · 2^k (b m) ≤ H!` and
  `2 A v' + u ≤ u k`;
* `anchored_grid_guards`: the guards `gridGuards` of the window schedule for the anchored stage
  family from those of the unanchored stage family (the horizon inequality is the same by
  `anchor_mesh`);
* `anchored_scheduled_far_node`: the far-node guard of the stage `t` at the window of the stage
  `t + 1` on the anchored stage family;
* `half_bounded_anchored`: `|a'_i/2| ≤ R_t` for every node `i` of the window of the stage `t + 1`
  on the anchored stage family, `R_t = taylorRadius` (the same radius as for the unanchored stage
  family, `anchored_radius_eq`), from `sourceReady g x`, `1 ≤ u`, `v + r ≤ p` and `anchorRoom`
  (`2^r b ≤ b + o ≤ 2 · 2^r b`). The offset guard `o ≤ b` of
  `NodeArgumentsHarmonic.stage_half_bounded` is replaced by `anchorRoom`, which gives `o' ≤ b'`.

The schedule is not changed by the anchor: the slack, the Taylor radius and the doublings of the
anchored stage family are those of the unanchored one (`anchored_slack_eq`, `anchored_radius_eq`, by
`rfl`); only the window, `2^D · 2^r b` nodes from the first node instead of `2^D · b`, moves.

Not proved here: the displayed hypotheses (`sourceReady g x`, `clockRoom`, `anchorRoom`, `1 ≤ u`,
the three order relations of the far node, the guards of the unanchored stage family).
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.AnchoredChainArguments

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.Products (fact)
open PrimeRemainderDyadicLaplaceQuadrature (Grid nodeDen nodeNum meshScale sourceReady)
open SignedGammaWindowSelection.Grid (scalarAt)
open ActualLaplaceFloor (farNode)
open ActualLaplaceFarNode (far_node_of_doublings)
open ActualScheduleClock (tail)
open ActualScheduleWindow (windowProgram gridGuards doublings scheduled_far_node)
open ActualScheduleFamily (stageGrid at_stage baseDoublings doublings_stage source_ready_stage grid_guards_stage)
open NodeArgumentsHarmonic (halfBounded stage_half_bounded)
open SlackScheduleProgram (taylorSlack taylorRadius)
open AnchoredChainGrid (anchorGrid anchor_clock_at anchor_den_at anchorRoom clockRoom anchor_node_num
  anchor_offset_room anchor_source_ready anchoredStage anchoredArgumentBody)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### The schedule does not move with the anchor -/

theorem anchored_slack_eq (cap : PTm 2) (g : Grid) (r ℓ : PTm 1) :
    taylorSlack cap (anchoredStage g r) ℓ = taylorSlack cap (stageGrid g) ℓ := rfl

theorem anchored_radius_eq (cap : PTm 2) (g : Grid) (r : PTm 1) (t k x : PTm n) :
    taylorRadius cap (anchoredStage g r) t k x = taylorRadius cap (stageGrid g) t k x := rfl

theorem anchored_doublings_eq (g : Grid) (r : PTm 1) (A x : PTm n) :
    doublings (anchoredStage g r) A x = doublings (stageGrid g) A x := rfl

/-! ### The mesh point -/

/-- `2^r b · m' = b · m`: both are `4 · 2^p`. -/
theorem anchor_mesh (g : Grid) (r : PTm 1) (x : PTm n) (hs : Γ ⊢[PRAAx] sourceReady g x)
    (hc : Γ ⊢[PRAAx] clockRoom g r x) :
    Γ ⊢[PRAAx] nodeDen (anchorGrid g r) x*meshScale (anchorGrid g r) x ≐ nodeDen g x*meshScale g x := by
  let v := scalarAt g.gridClock x
  let ρ := scalarAt r x
  let p := scalarAt g.logClock x
  have eA : Γ ⊢[PRAAx] p ≐ (v+ρ)+monus p (v+ρ) := eq_add_of_le hc
  have eB : Γ ⊢[PRAAx] p ≐ v+monus p v := eq_add_of_le hs.andE₁
  have pA : Γ ⊢[PRAAx] pw two p ≐ pw two (v+ρ)*pw two (monus p (v+ρ)) :=
    (congrAp2 powF eA (.eqRefl two)).eqTrans (pw_add two _ _)
  have pB : Γ ⊢[PRAAx] pw two p ≐ pw two v*pw two (monus p v) :=
    (congrAp2 powF eB (.eqRefl two)).eqTrans (pw_add two _ _)
  show Γ ⊢[PRAAx] nodeDen (anchorGrid g r) x*(num 4*pw two (monus p (scalarAt (anchorGrid g r).gridClock x))) ≐
    pw two v*(num 4*pw two (monus p v))
  rw [anchor_den_at, anchor_clock_at]
  have l1 : Γ ⊢[PRAAx] pw two (v+ρ)*(num 4*pw two (monus p (v+ρ))) ≐
      num 4*(pw two (v+ρ)*pw two (monus p (v+ρ))) := by ipra_ring
  have l2 : Γ ⊢[PRAAx] num 4*(pw two v*pw two (monus p v)) ≐ pw two v*(num 4*pw two (monus p v)) := by
    ipra_ring
  exact l1.eqTrans ((congrMul (.eqRefl _) (pA.eqSymm.eqTrans pB)).eqTrans l2)

/-! ### The far node -/

/-- **The far-node inequality on the anchored grid.** The anchored argument of the node `M` is at
least `A` if the node lies `k` doublings to the right of the anchor, the horizon exceeds the mesh
point `2^k (b m)`, and `2 A v' + u ≤ u k`. -/
theorem far_node_anchored (g : Grid) (r : PTm 1) (M x A k : PTm n) (hs : Γ ⊢[PRAAx] sourceReady g x)
    (hc : Γ ⊢[PRAAx] clockRoom g r x) (room : Γ ⊢[PRAAx] anchorRoom g r x)
    (reach : Γ ⊢[PRAAx] le (pw two k*pw two (scalarAt g.gridClock x+scalarAt r x)) (nodeNum g M x))
    (large : Γ ⊢[PRAAx] le (two*(pw two k*(nodeDen g x*meshScale g x))) (fact (scalarAt g.source.horizon x)))
    (count : Γ ⊢[PRAAx] le (two*A*scalarAt g.shiftDenominator x+scalarAt g.shiftNumerator x)
      (scalarAt g.shiftNumerator x*k)) :
    Γ ⊢[PRAAx] farNode (anchorGrid g r) M x A := by
  have reach' : Γ ⊢[PRAAx] le (pw two k*nodeDen (anchorGrid g r) x) (nodeNum (anchorGrid g r) M x) := by
    rw [anchor_den_at]
    exact le_congr (.eqRefl _) (anchor_node_num g r M x room.andE₁).eqSymm reach
  have large' : Γ ⊢[PRAAx] le (two*(pw two k*(nodeDen (anchorGrid g r) x*meshScale (anchorGrid g r) x)))
      (fact (scalarAt (anchorGrid g r).source.horizon x)) :=
    le_congr (congrMul (.eqRefl two) (congrMul (.eqRefl _) (anchor_mesh g r x hs hc).eqSymm)) (.eqRefl _) large
  exact far_node_of_doublings (anchorGrid g r) M x A k (anchor_source_ready g r x hs hc) reach' large' count

/-- The horizon inequality of the window guards at the base datum, from the guards of the stage
family at one stage. -/
theorem base_large_of_guards (g : Grid) (A t x : PTm n) (guards : Γ ⊢[PRAAx] gridGuards (stageGrid g) A t x) :
    Γ ⊢[PRAAx] le (two*(pw two (baseDoublings g A x)*(nodeDen g x*meshScale g x)))
      (fact (scalarAt g.source.horizon x)) := by
  have hgrid : Γ ⊢[PRAAx] scalarAt (stageGrid g).gridClock (pairT t x) ≐ scalarAt g.gridClock x := at_stage _ t x
  have hlog : Γ ⊢[PRAAx] scalarAt (stageGrid g).logClock (pairT t x) ≐ scalarAt g.logClock x := at_stage _ t x
  have hden : Γ ⊢[PRAAx] nodeDen (stageGrid g) (pairT t x) ≐ nodeDen g x := congrAp2 powF hgrid (.eqRefl two)
  have hmesh : Γ ⊢[PRAAx] meshScale (stageGrid g) (pairT t x) ≐ meshScale g x :=
    congrMul (.eqRefl (num 4)) (congrAp2 powF (congrMonus hlog hgrid) (.eqRefl two))
  have hfact : Γ ⊢[PRAAx] fact (scalarAt (stageGrid g).source.horizon (pairT t x)) ≐ fact (scalarAt g.source.horizon x) :=
    congrAp2 factF (at_stage _ t x) (.eqRefl zero)
  have hpow : Γ ⊢[PRAAx] pw two (doublings (stageGrid g) A x) ≐ pw two (baseDoublings g A x) :=
    congrAp2 powF (doublings_stage g A x) (.eqRefl two)
  exact le_congr (congrMul (.eqRefl two) (congrMul hpow (congrMul hden hmesh))) hfact guards.andE₂.andE₂

/-- **The window guards of the anchored stage family** from those of the unanchored one. -/
theorem anchored_grid_guards (g : Grid) (r : PTm 1) (A t x : PTm n) (hs : Γ ⊢[PRAAx] sourceReady g x)
    (hc : Γ ⊢[PRAAx] clockRoom g r x) (guards : Γ ⊢[PRAAx] gridGuards (stageGrid g) A t x) :
    Γ ⊢[PRAAx] gridGuards (anchoredStage g r) A t x := by
  have pos : Γ ⊢[PRAAx] le one (scalarAt (anchorGrid g r).shiftNumerator x) :=
    le_congr (.eqRefl _) (at_stage g.shiftNumerator t x) guards.andE₂.andE₁
  have large : Γ ⊢[PRAAx] le (two*(pw two (baseDoublings (anchorGrid g r) A x)*
      (nodeDen (anchorGrid g r) x*meshScale (anchorGrid g r) x))) (fact (scalarAt (anchorGrid g r).source.horizon x)) :=
    le_congr (congrMul (.eqRefl two) (congrMul (.eqRefl _) (anchor_mesh g r x hs hc).eqSymm)) (.eqRefl _)
      (base_large_of_guards g A t x guards)
  exact grid_guards_stage (anchorGrid g r) A t x pos large

/-- **The far-node guard on the anchored stage family**: the anchored argument of the last node of
the window of the stage `t + 1` is at least `32 τ`. -/
theorem anchored_scheduled_far_node (g : Grid) (r : PTm 1) (cap : PTm 2) (t k x : PTm n)
    (hs : Γ ⊢[PRAAx] sourceReady g x) (hc : Γ ⊢[PRAAx] clockRoom g r x)
    (guards : Γ ⊢[PRAAx] gridGuards (stageGrid g) (num 32*tail cap t k x) t x) :
    Γ ⊢[PRAAx] farNode (anchoredStage g r) (inst3 (windowProgram (anchoredStage g r) cap) (succ t) k x) (pairT t x)
      (num 32*tail cap t k x) :=
  scheduled_far_node (anchoredStage g r) cap t k x (source_ready_stage _ t x (anchor_source_ready g r x hs hc))
    (anchored_grid_guards g r _ t x hs hc guards)

/-! ### The half arguments -/

/-- **The half-argument bound on the anchored stage family**: `|a'_i/2| ≤ R_t` at every node of the
window of the stage `t + 1`, with no offset guard: `anchorRoom` gives `o' ≤ b'`. -/
theorem half_bounded_anchored (g : Grid) (r : PTm 1) (cap : PTm 2) (t k x : PTm n)
    (hs : Γ ⊢[PRAAx] sourceReady g x) (hc : Γ ⊢[PRAAx] clockRoom g r x) (room : Γ ⊢[PRAAx] anchorRoom g r x)
    (pos : Γ ⊢[PRAAx] le one (scalarAt g.shiftNumerator x)) :
    Γ ⊢[PRAAx] halfBounded (anchoredArgumentBody g r) (inst3 (windowProgram (anchoredStage g r) cap) (succ t) k x)
      (pairT t x) (taylorRadius cap (anchoredStage g r) t k x) :=
  stage_half_bounded (anchorGrid g r) cap t k x (source_ready_stage _ t x (anchor_source_ready g r x hs hc))
    (le_congr (.eqRefl _) (at_stage g.shiftNumerator t x).eqSymm pos) (anchor_offset_room g r x room)

#print axioms anchor_mesh
#print axioms far_node_anchored
#print axioms anchored_grid_guards
#print axioms anchored_scheduled_far_node
#print axioms half_bounded_anchored

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.AnchoredChainArguments
