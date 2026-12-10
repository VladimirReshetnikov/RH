import IPRADerivations.AnalyticNumberTheory.GRH.Completion.FloorFromMarginNode
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.FloorFromMarginCaps
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHLargeValueNode

/-!
# The exclusion of a failed source floor from margins of the character tables modulo 18480

`RHSourceFloorExclusion.SourceFloorExclusion Γ N y` is `exclusionContext Γ N y 1 ⊢ ⊥`: a failed
source floor of the modulus one at a node of the remaining region is contradictory; the two
exclusions at the cutoffs give `[] ⊢ RiemannIPRA.RH` (`rh_of_exclusion`). This module derives the
exclusion from a margin of the product of the character tables modulo `Q = towerLevel = 18480`
at the node, or at a point of a mesh near the node.

Notation: the terms that the node test reads, over the three binders (column, row, list index)
of the node scan, at the modulus one:

    `nodeJ y = reportJT 1 y`,  `nodeL N = reportLT N`      (lifted under the three binders),
    `nodeS N y` the grid denominator,  `nodeH y = J + 8`,
    `nodeColumn`, `nodeRow` the column and the row,  `nodeSample N y` the listed sample `u`,
    `nodePoint N y = chartPoint (vertexCenter J S H j) u`  the chart point `z` of the node.

`Δ = exclusionContext Γ N y 1`, `k_1 = prescribedStage 1 J L`, `C = costCap Q J`,
`P = characterTable Q J k (reportSplitStage Q J L)`, `M = charCap Q J`, `D′ = D·M^(count Q)`.

## Results

* `exclusion_context_eq`: the exclusion context in these terms: the failed floor at the node, the
  eight formulas of the remaining region and the node context of the principal scan.
* `eligible_node`: the node is eligible (`PrincipalSourceFloorEligible.eligible_at_node`).
* `small_at_node`: `Δ ⊢ |T(z)| ≤ 4779·C/2^(k_1)` for the principal table `T` of the level `Q`.
* `exclusion_of_node_margin`: `Δ ⊢ |P(x)| ≥ a/D` at a point `x` with `Δ ⊢ x ≐ z`, the caps about
  `z` and `Δ ⊢ 4779·C·D′ < a·2^(k_1)` give `SourceFloorExclusion Γ N y`.
* `caps_at_node`: the caps of all tables on the disk of radius `1/10` about the node are derived
  (`FloorFromMarginCaps.node_caps`), and `exclusion_of_margin_at_node`: hence the exclusion from
  the margin at `x ≐ z` and the size inequality alone.
* `exclusion_of_near_margin`: the same from a margin at a canonical point `x` with
  `Δ ⊢ |z − x| ≤ e/F`, `2·Dc·e ≤ F`, the caps about `x`, and
  `Δ ⊢ (8·Dc·M·e·2^(k_1) + 4779·C·F)·D′ < a·F·2^(k_1)`.
* `exclusion_of_close_margin`: the same from a margin of `characterTable Q J k kp` at `x` for an
  arbitrary stage `kp`, and `Δ ⊢ |source Q J (kp+1) (x) − T(z)| ≤ e/F`.
* `MeshCover Γ N y` (the hypothesis schema): a mesh program `c : PTm 2`, an index `sel` and a
  datum `d` over the three binders, such that the node is within `e/F` of the mesh point
  `c(sel, d)` (the covering condition), with the margin of `P` at that mesh point, the caps about
  it and the size inequality. `exclusion_of_mesh_cover`: it gives `SourceFloorExclusion Γ N y`.
* `rh_of_mesh_covers`: `[] ⊢ RiemannIPRA.RH` from `MeshCover unitContext n n` and
  `MeshCover unitContext n (2n)` (`n = cutoff`).

Not proved here: no instance of `MeshCover` is constructed. Its fields are hypotheses: the
covering of the nodes by the mesh (`cover`; the nodes of the remaining region are off the real
axis, so the mesh of `RealSegmentMesh` does not cover them), the margin at the selected mesh point
(`margin`, the conclusion of the margin theorems at the index `sel`), the caps about the mesh
point (`caps`; `FloorFromMarginCaps.wide_caps` gives them if `|c(sel, d)| ≤ anchor J − 19/40`,
`Dc = 10`), and the size inequality (`size`), which is NOT a consequence of the parameters of the
report scan: see `FloorFromMarginNode`. In `exclusion_of_margin_at_node` the remaining hypotheses
are the margin at the node (`low`, `ex`) and the size inequality.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.FloorFromMarginExclusion

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open CompletionPointwise (principalNodeContext)
open CountedDiskPrincipalClearanceGrid (mesh)
open CountedDiskPrincipalSourceClearance (clearanceDenominator)
open CountedDiskPrincipalSplitChart (reportSplitStage)
open CountedDiskPrincipalTaylorChart (vertexCenter)
open CountedDiskRetainedTaylorChart (chartPoint)
open CountedGridResolutionTerm (resolutionT)
open GaussianCoefficientNameBounds (unit)
open GaussianRationalHorner (canonical evaluate)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalLowerBounds (lower)
open GaussianRationalSquareGrid (grid)
open GeneratedExponentTables (count)
open OneSidedReportScaleTerms (reportJT reportLT)
open PrincipalRightGridFormula (denominatorT)
open PrincipalSourceFloorEligible (eligible_at_node)
open PrincipalSourceFloorNode (Eligible)
open PrincipalTaylorPrescribedBudget (prescribedStage)
open PrincipalTaylorSplit (source)
open RHEndpoint (cutoff_ge)
open RHEndpointUnit (cutoff unitContext)
open RHSourceFloorExclusion (exclusionContext SourceFloorExclusion shift_lift_one rh_of_exclusion)
open RHSourceFloorRegion (failedFloorAt remainingGuards)
open RightGridVertexMargin (liftGrid)
open RHLargeValueNode (lift_J lift_L)
open FarRightSums (ordinals)
open MarginFamilyCap (capBlocks)
open MarginFamilyCharacters (charTableF charData charCap)
open MarginFamilyCharacterMargin (characterTable)
open RHLevelTowerBudget (costCap)
open RHLevelTowerChain (towerLevel)
open FloorFromMarginCaps (node_caps)
open FloorFromMarginNode (tower_modulus guards_half guards_left small_of_guards node_margin_absurd
  node_margin_absurd_near node_margin_absurd_close)
open scoped Fm

variable {n : ℕ}

/-! ### The terms of the node -/

/-- The chart level `reportJT 1 y` under the three binders of the node scan. -/
def nodeJ (y : PTm n) : PTm (n+3) := reportJT one (Syn.shift (liftGrid y))

/-- The length `reportLT N` under the three binders of the node scan. -/
def nodeL (N : PTm n) : PTm (n+3) := reportLT (Syn.shift (liftGrid N))

/-- The grid denominator of the node scan at the modulus one. -/
def nodeS (N y : PTm n) : PTm (n+3) :=
  let q' := liftGrid (one : PTm n)
  let L' := liftGrid (reportLT N)
  let H' := liftGrid (reportJT (one : PTm n) y)+num 8
  Syn.shift (denominatorT q' L' H' (resolutionT q' L' H'))

/-- The height `J + 8` of the node scan. -/
def nodeH (y : PTm n) : PTm (n+3) := Syn.shift (liftGrid (reportJT (one : PTm n) y)+num 8)

/-- The row of the node. -/
def nodeRow : PTm (n+3) := Syn.shift (var 0 : PTm (n+2))

/-- The column of the node. -/
def nodeColumn : PTm (n+3) := Syn.shift (var 1 : PTm (n+2))

/-- The listed sample `u` of the node: entry `var 0` of the signed chart list. -/
def nodeSample (N y : PTm n) : PTm (n+3) :=
  let q' := liftGrid (one : PTm n)
  let J' := liftGrid (reportJT (one : PTm n) y)
  let L' := liftGrid (reportLT N)
  entry (grid one (Syn.shift
    (mesh q' J' (succ (reportSplitStage q' J' L')) (clearanceDenominator q' J' L')))) (var 0)

/-- The chart point `z = c_j + (15/8) u` of the node. -/
def nodePoint (N y : PTm n) : PTm (n+3) :=
  chartPoint (vertexCenter (nodeJ y) (nodeS N y) (nodeH y) nodeRow) (nodeSample N y)

/-- **The exclusion context at the modulus one in the terms of the node.** -/
theorem exclusion_context_eq (Γ : List (Fm PTm n)) (N y : PTm n) :
    exclusionContext Γ N y one =
      failedFloorAt one (nodeJ y) (nodeL N) (nodeS N y) (nodeH y) nodeRow (nodeSample N y) ::
        (remainingGuards one (nodeJ y) (nodeL N) (nodeS N y) (nodeH y) nodeRow (nodeSample N y) ++
          principalNodeContext Γ N y one) := by
  unfold exclusionContext nodeJ nodeL nodeS nodeH nodeRow nodeSample
  dsimp only
  rw [shift_lift_one, lift_J, lift_L]

variable {Γ : List (Fm PTm n)}

/-- **The node is eligible.** -/
theorem eligible_node (N y : PTm n) (hN : Γ ⊢[PRAAx] le (num 100) N) :
    Eligible (principalNodeContext Γ N y one) one (nodeJ y) (nodeL N) (nodeS N y) (nodeH y)
      nodeColumn nodeRow (nodeSample N y) := by
  have e := eligible_at_node (Γ := Γ) N y one (le_refl one) hN
  unfold nodeJ nodeL nodeS nodeH nodeColumn nodeRow nodeSample
  dsimp only at e ⊢; rw [shift_lift_one, lift_J, lift_L] at e
  exact e

/-- The facts of the node in the exclusion context: eligibility, the eight formulas of the
remaining region, and the failed floor. -/
theorem node_facts (N y : PTm n) (hN : Γ ⊢[PRAAx] le (num 100) N) :
    Eligible (exclusionContext Γ N y one) one (nodeJ y) (nodeL N) (nodeS N y) (nodeH y)
        nodeColumn nodeRow (nodeSample N y) ∧
      (∀ φ ∈ remainingGuards one (nodeJ y) (nodeL N) (nodeS N y) (nodeH y) nodeRow
        (nodeSample N y), exclusionContext Γ N y one ⊢[PRAAx] φ) ∧
      (exclusionContext Γ N y one ⊢[PRAAx]
        failedFloorAt one (nodeJ y) (nodeL N) (nodeS N y) (nodeH y) nodeRow (nodeSample N y)) := by
  rw [exclusion_context_eq]
  exact ⟨(eligible_node N y hN).weaken
      (fun φ hφ => List.mem_cons_of_mem _ (List.mem_append_right _ hφ)),
    fun φ hφ => .hyp (List.mem_cons_of_mem _ (List.mem_append_left _ hφ)), Prf.hyp0⟩

/-- **The small value of the principal table of the level 18480 at every node of the remaining
region where the floor of the modulus one fails.** -/
theorem small_at_node (N y : PTm n) (hN : Γ ⊢[PRAAx] le (num 100) N) :
    exclusionContext Γ N y one ⊢[PRAAx]
      bounded (evaluate (source towerLevel (nodeJ y)
          (succ (reportSplitStage towerLevel (nodeJ y) (nodeL N)))) (nodePoint N y))
        (num 4779*costCap towerLevel (nodeJ y)) (unit (prescribedStage one (nodeJ y) (nodeL N))) :=
  have f := node_facts (Γ := Γ) N y hN
  small_of_guards (nodeJ y) (nodeL N) (nodeS N y) (nodeH y) nodeRow (nodeSample N y) nodeColumn
    f.1 f.2.1 f.2.2

/-! ### The exclusion from a margin -/

/-- **The exclusion from a margin at the node.** -/
theorem exclusion_of_node_margin (N y : PTm n) (hN : Γ ⊢[PRAAx] le (num 100) N)
    (k Dc a D x : PTm (n+3))
    (hDc : exclusionContext Γ N y one ⊢[PRAAx] le one Dc)
    (hD : exclusionContext Γ N y one ⊢[PRAAx] le one D)
    (ex : exclusionContext Γ N y one ⊢[PRAAx] x ≐ nodePoint N y)
    (caps : exclusionContext Γ N y one ⊢[PRAAx]
      capBlocks charTableF (ordinals (succ (count towerLevel)))
        (charData towerLevel (nodeJ y) k (reportSplitStage towerLevel (nodeJ y) (nodeL N)))
        (succ (count towerLevel)) (nodePoint N y) one Dc (charCap towerLevel (nodeJ y)))
    (low : exclusionContext Γ N y one ⊢[PRAAx] lower
      (evaluate (characterTable towerLevel (nodeJ y) k
        (reportSplitStage towerLevel (nodeJ y) (nodeL N))) x) a D)
    (size : exclusionContext Γ N y one ⊢[PRAAx] lt
      ((num 4779*costCap towerLevel (nodeJ y))*
        (D * pw (charCap towerLevel (nodeJ y)) (count towerLevel)))
      (a*unit (prescribedStage one (nodeJ y) (nodeL N)))) :
    SourceFloorExclusion Γ N y :=
  have f := node_facts (Γ := Γ) N y hN
  node_margin_absurd (nodeJ y) (nodeL N) (nodeS N y) (nodeH y) nodeRow (nodeSample N y) k Dc a D x
    Fm.bot f.1.hL f.1.hS f.1.hH f.1.hj f.1.hu (guards_half _ _ _ _ _ _ f.1.hL f.2.1)
    (guards_left _ _ _ _ _ _ f.2.1) f.2.2 hDc hD ex caps low size

/-- **The caps of the tables of all characters modulo 18480 about the node**, on the disk of
radius `1/10`, for arbitrary stages `k`, `kp`. -/
theorem caps_at_node (N y : PTm n) (hN : Γ ⊢[PRAAx] le (num 100) N) (k kp : PTm (n+3)) :
    exclusionContext Γ N y one ⊢[PRAAx]
      capBlocks charTableF (ordinals (succ (count towerLevel)))
        (charData towerLevel (nodeJ y) k kp) (succ (count towerLevel)) (nodePoint N y) one
        (num 10) (charCap towerLevel (nodeJ y)) :=
  have f := node_facts (Γ := Γ) N y hN
  node_caps towerLevel (nodeJ y) k kp (nodeS N y) (nodeH y) nodeRow (nodeSample N y) tower_modulus
    f.1.hS f.1.hH f.1.hj f.1.hu (guards_half _ _ _ _ _ _ f.1.hL f.2.1)
    (guards_left _ _ _ _ _ _ f.2.1)

/-- **The exclusion from a margin at the node and the size inequality.** The caps are derived. -/
theorem exclusion_of_margin_at_node (N y : PTm n) (hN : Γ ⊢[PRAAx] le (num 100) N)
    (k a D x : PTm (n+3))
    (hD : exclusionContext Γ N y one ⊢[PRAAx] le one D)
    (ex : exclusionContext Γ N y one ⊢[PRAAx] x ≐ nodePoint N y)
    (low : exclusionContext Γ N y one ⊢[PRAAx] lower
      (evaluate (characterTable towerLevel (nodeJ y) k
        (reportSplitStage towerLevel (nodeJ y) (nodeL N))) x) a D)
    (size : exclusionContext Γ N y one ⊢[PRAAx] lt
      ((num 4779*costCap towerLevel (nodeJ y))*
        (D * pw (charCap towerLevel (nodeJ y)) (count towerLevel)))
      (a*unit (prescribedStage one (nodeJ y) (nodeL N)))) :
    SourceFloorExclusion Γ N y :=
  exclusion_of_node_margin N y hN k (num 10) a D x (Common.one_le_succ (num 9)) hD ex
    (caps_at_node N y hN k _) low size

/-- **The exclusion from a margin at a point near the node.** -/
theorem exclusion_of_near_margin (N y : PTm n) (hN : Γ ⊢[PRAAx] le (num 100) N)
    (k Dc a D x e F : PTm (n+3))
    (hx : exclusionContext Γ N y one ⊢[PRAAx] canonical x)
    (hDc : exclusionContext Γ N y one ⊢[PRAAx] le one Dc)
    (hD : exclusionContext Γ N y one ⊢[PRAAx] le one D)
    (hF : exclusionContext Γ N y one ⊢[PRAAx] le one F)
    (near : exclusionContext Γ N y one ⊢[PRAAx] distanceBounded (nodePoint N y) x e F)
    (hstep : exclusionContext Γ N y one ⊢[PRAAx] le (two*(Dc*e)) F)
    (caps : exclusionContext Γ N y one ⊢[PRAAx]
      capBlocks charTableF (ordinals (succ (count towerLevel)))
        (charData towerLevel (nodeJ y) k (reportSplitStage towerLevel (nodeJ y) (nodeL N)))
        (succ (count towerLevel)) x one Dc (charCap towerLevel (nodeJ y)))
    (low : exclusionContext Γ N y one ⊢[PRAAx] lower
      (evaluate (characterTable towerLevel (nodeJ y) k
        (reportSplitStage towerLevel (nodeJ y) (nodeL N))) x) a D)
    (size : exclusionContext Γ N y one ⊢[PRAAx] lt
      (((num 8*(Dc*charCap towerLevel (nodeJ y))*e)*unit (prescribedStage one (nodeJ y) (nodeL N))+
          (num 4779*costCap towerLevel (nodeJ y))*F)*
        (D * pw (charCap towerLevel (nodeJ y)) (count towerLevel)))
      (a*(F*unit (prescribedStage one (nodeJ y) (nodeL N))))) :
    SourceFloorExclusion Γ N y :=
  have f := node_facts (Γ := Γ) N y hN
  node_margin_absurd_near (nodeJ y) (nodeL N) (nodeS N y) (nodeH y) nodeRow (nodeSample N y) k Dc
    a D x e F Fm.bot f.1.hL f.1.hS f.1.hH f.1.hj f.1.hu (guards_half _ _ _ _ _ _ f.1.hL f.2.1)
    (guards_left _ _ _ _ _ _ f.2.1) f.2.2 hx hDc hD hF near hstep caps low size

/-- **The exclusion from a margin of the tables of another stage, or at another point**, with the
closeness of the two values as a hypothesis. -/
theorem exclusion_of_close_margin (N y : PTm n) (hN : Γ ⊢[PRAAx] le (num 100) N)
    (k kp Dc a D x e F : PTm (n+3))
    (hx : exclusionContext Γ N y one ⊢[PRAAx] canonical x)
    (hDc : exclusionContext Γ N y one ⊢[PRAAx] le one Dc)
    (hD : exclusionContext Γ N y one ⊢[PRAAx] le one D)
    (hF : exclusionContext Γ N y one ⊢[PRAAx] le one F)
    (caps : exclusionContext Γ N y one ⊢[PRAAx]
      capBlocks charTableF (ordinals (succ (count towerLevel)))
        (charData towerLevel (nodeJ y) k kp) (succ (count towerLevel)) x one Dc
        (charCap towerLevel (nodeJ y)))
    (low : exclusionContext Γ N y one ⊢[PRAAx] lower
      (evaluate (characterTable towerLevel (nodeJ y) k kp) x) a D)
    (close : exclusionContext Γ N y one ⊢[PRAAx] distanceBounded
      (evaluate (source towerLevel (nodeJ y) (succ kp)) x)
      (evaluate (source towerLevel (nodeJ y)
        (succ (reportSplitStage towerLevel (nodeJ y) (nodeL N)))) (nodePoint N y)) e F)
    (size : exclusionContext Γ N y one ⊢[PRAAx] lt
      ((e*unit (prescribedStage one (nodeJ y) (nodeL N))+
          (num 4779*costCap towerLevel (nodeJ y))*F)*
        (D * pw (charCap towerLevel (nodeJ y)) (count towerLevel)))
      (a*(F*unit (prescribedStage one (nodeJ y) (nodeL N))))) :
    SourceFloorExclusion Γ N y :=
  have f := node_facts (Γ := Γ) N y hN
  node_margin_absurd_close (nodeJ y) (nodeL N) (nodeS N y) (nodeH y) nodeRow (nodeSample N y) k kp
    Dc a D x e F Fm.bot f.1.hL f.1.hS f.1.hH f.1.hj f.1.hu (guards_half _ _ _ _ _ _ f.1.hL f.2.1)
    (guards_left _ _ _ _ _ _ f.2.1) f.2.2 hx hDc hD hF caps low close size

/-! ### The hypothesis schema: a mesh that covers the nodes -/

/-- **A mesh with margins that covers the nodes of the remaining region (hypothesis schema).**
`c` is a mesh program in the variables (index, datum); `sel` and `d` are the index and the datum
selected for the node, terms over the three binders of the node scan. All derivations are in the
exclusion context of the node. -/
structure MeshCover (Γ : List (Fm PTm n)) (N y : PTm n) where
  /-- The mesh program. -/
  c : PTm 2
  /-- The index of the mesh point selected for the node. -/
  sel : PTm (n+3)
  /-- The datum of the mesh. -/
  d : PTm (n+3)
  /-- The stage of the nonprincipal tables. -/
  k : PTm (n+3)
  /-- The denominator of the radius `1/Dc` of the caps. -/
  Dc : PTm (n+3)
  /-- The margin `a/D` of the product table at the mesh point. -/
  a : PTm (n+3)
  D : PTm (n+3)
  /-- The distance `e/F` from the node to the mesh point. -/
  e : PTm (n+3)
  F : PTm (n+3)
  point_canonical : exclusionContext Γ N y one ⊢[PRAAx] canonical (inst2 c sel d)
  radius_positive : exclusionContext Γ N y one ⊢[PRAAx] le one Dc
  margin_positive : exclusionContext Γ N y one ⊢[PRAAx] le one D
  distance_positive : exclusionContext Γ N y one ⊢[PRAAx] le one F
  /-- The covering condition: the node is within `e/F` of the selected mesh point. -/
  cover : exclusionContext Γ N y one ⊢[PRAAx]
    distanceBounded (nodePoint N y) (inst2 c sel d) e F
  /-- The distance is at most half the radius of the caps. -/
  step : exclusionContext Γ N y one ⊢[PRAAx] le (two*(Dc*e)) F
  /-- The caps of all tables about the mesh point. -/
  caps : exclusionContext Γ N y one ⊢[PRAAx]
    capBlocks charTableF (ordinals (succ (count towerLevel)))
      (charData towerLevel (nodeJ y) k (reportSplitStage towerLevel (nodeJ y) (nodeL N)))
      (succ (count towerLevel)) (inst2 c sel d) one Dc (charCap towerLevel (nodeJ y))
  /-- The margin of the product table at the mesh point. -/
  margin : exclusionContext Γ N y one ⊢[PRAAx] lower
    (evaluate (characterTable towerLevel (nodeJ y) k
      (reportSplitStage towerLevel (nodeJ y) (nodeL N))) (inst2 c sel d)) a D
  /-- The size inequality between the margin of the factor and the small value. -/
  size : exclusionContext Γ N y one ⊢[PRAAx] lt
    (((num 8*(Dc*charCap towerLevel (nodeJ y))*e)*unit (prescribedStage one (nodeJ y) (nodeL N))+
        (num 4779*costCap towerLevel (nodeJ y))*F)*
      (D * pw (charCap towerLevel (nodeJ y)) (count towerLevel)))
    (a*(F*unit (prescribedStage one (nodeJ y) (nodeL N))))

/-- **The exclusion of a failed source floor from a mesh with margins that covers the nodes.** -/
theorem exclusion_of_mesh_cover (N y : PTm n) (hN : Γ ⊢[PRAAx] le (num 100) N)
    (m : MeshCover Γ N y) : SourceFloorExclusion Γ N y :=
  exclusion_of_near_margin N y hN m.k m.Dc m.a m.D (inst2 m.c m.sel m.d) m.e m.F m.point_canonical
    m.radius_positive m.margin_positive m.distance_positive m.cover m.step m.caps m.margin m.size

/-- **`RiemannIPRA.RH` from meshes with margins that cover the nodes at the two cutoffs.** -/
theorem rh_of_mesh_covers (mN : MeshCover unitContext cutoff cutoff)
    (m2N : MeshCover unitContext cutoff (two*cutoff)) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Riemann.RiemannIPRA.RH :=
  rh_of_exclusion (exclusion_of_mesh_cover cutoff cutoff cutoff_ge mN)
    (exclusion_of_mesh_cover cutoff (two*cutoff) cutoff_ge m2N)

#print axioms exclusion_context_eq
#print axioms small_at_node
#print axioms exclusion_of_node_margin
#print axioms caps_at_node
#print axioms exclusion_of_margin_at_node
#print axioms exclusion_of_near_margin
#print axioms exclusion_of_close_margin
#print axioms exclusion_of_mesh_cover
#print axioms rh_of_mesh_covers

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.FloorFromMarginExclusion
