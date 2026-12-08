import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RetainedMeshFloorNode
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.CompletionFrontier

/-!
# The retained root guard, and the closed judgment, from floors at finitely many nodes

`RetainedSourceClearanceGoal.RetainedSourceFloor` asks for a floor on the stored retained Taylor
table at every canonical Gaussian rational point of a disk (an unbounded quantifier);
`RetainedRootFloor` asks for it at the selected roots only. This module replaces both by a floor at
the nodes of an explicit finite mesh, the retained counterpart of the principal input
`PrincipalSourceFloor.SourceNodeFloor`.

Notation, in the context of a retained slot (an unresolved vertex `(i, j)` and a retained ordinal
`b < count q`; see `RetainedSourceClearanceGoal`): `J = reportJT q y`, `L = reportLT N`,
`β = majorantBits q J`, `γ = binaryLength (128 L)`, `D = 2^{β(13+11γ)+1}` the counted resolution,
`t = reportSplitStage q J L` the split stage (`2^{t+1} = 8D`), `c` the point of real part two on the
ordinate of the vertex, `w` the chart coordinate of the vertex (`vertexQuery S i`),
`B = 2^{γ-1}` (`unit (separationPrecision L)`), and `T(z) = entry (values q J (t+1) z) (b+1)` the
stored value of the scheduled Taylor table of the `b`-th retained packet.

* `RetainedMeshFloor Γ N y q` (the named hypothesis): in the slot context,
  `RetainedMeshFloorNode.meshFloor`, that is: for every node index `k < (2M+1)²` of the square grid
  `u_k` of spacing `1/M` on `[-1,1]²` with `|u_k| ≤ 1` and `|w − u_k| ≤ 1/B + 1/M`,

    `|T(c + (15/8) u_k)| ≥ 3 · 2^{-(t+1)} = 3/(8D)`.

  The node index is bound by an explicit bounded quantifier; the truth value of the formula is the
  primitive recursive bit `RetainedMeshFloorNode.meshBit`.

The mesh size and the slack, as explicit terms. With `K = t + 1`, `N_K = termCountFor q J K` (the
length of the table), `U = anchor J = 1024 (J+12)²`, `A = magnitude q J = 2^11 (q+1) (U+1)²`:

  `lip = A · Σ_{i < N_K - 1} (i+1) U^i`        (`CountedDiskPrincipalClearanceGrid.lip q J K`),
  `M = 16 · 2^{t+1} · (lip + 1)`               (`RetainedMeshFloorNode.meshSize q J t`).

`lip` is a Lipschitz constant of `T` on `|z| ≤ U` (from the coefficient cap `|C_i| ≤ A`), so on the
chart, where distances are multiplied by `15/8 ≤ 2`, neighbouring nodes change `T` by at most
`2 lip / M ≤ 2^{-(t+1)}`. Node floor `3 · 2^{-(t+1)}` minus this Lipschitz slack `2^{-(t+1)}` is the
floor `2 · 2^{-(t+1)}` of `RetainedRootFloor` at every selected root near `w`.

Comparison with the margin. The node floor is `3/(8D)`; the contract it finally yields
(`RetainedSlotGoal`) is `|T(vertex)| ≥ 1/D`. The node floor is smaller than the delivered margin by
the factor `8/3`, against the factor `4` of `RetainedSourceFloor`: the mesh form asks for a
slightly larger floor (by `3/2`) at finitely many points instead of `1/(4D)` at all points.

Proved, for every context `Γ` deriving `q ≥ 1`, `N ≥ 100`, `y ≥ 100`:

* `root_floor_of_mesh_floor`: `RetainedMeshFloor → RetainedRootFloor`;
* `root_guard_of_mesh_floor`, `slot_goal_of_mesh_floor`, `vertex_goal_of_mesh_floor`: the root
  guard and the retained per-slot and per-vertex contracts;
* `retained_reports_of_mesh_floors`: the two retained contracts of the final assembly;
* `grh_of_mesh_floors`: `[] ⊢ RiemannIPRA.GRH` from `SourceNodeFloor` at `N` and `2N` and
  `RetainedMeshFloor` at `N` and `2N` (the cutoffs of the divisor context). All four inputs are
  floors on stored primitive recursive tables at finitely many explicit nodes, indexed by bounded
  object variables.

Not proved: `RetainedMeshFloor` at either cutoff, and `SourceNodeFloor` at either cutoff. They are
explicit named hypotheses of every theorem here.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedMeshFloorGoal

open_ipra
open LeanProofs.IPRA.Analysis
open CompletionInput (divisor divisorContext)
open CompletionPointwise (RetainedSlotGoal RetainedVertexGoal vertices_of_slots)
open CountedDiskPrincipalReportMargin (separationPrecision)
open CountedDiskPrincipalSplitChart (reportSplitStage)
open CountedDiskPrincipalTaylorChart (vertexCenter vertexQuery)
open GaussianCoefficientNameBounds (unit unit_positive)
open OneSidedReportScaleTerms (reportJT reportLT)
open PrincipalSourceFloor (SourceNodeFloor)
open RetainedCharacterPerronGRHEndpoint (reportCutoff)
open RetainedCountedMarginContext (scaleH scaleS slotContext column row lift slot_facts)
open RetainedCountedMarginGoal (RetainedRootGuard)
open RetainedMeshFloorNode (meshFloor root_floor_of_mesh)
open RetainedSourceClearanceGoal (RetainedRootFloor root_guard_of_root_floor)
open RetainedVertexCapGoal (slot_goal_of_guard)

variable {n : ℕ}

/-- **Retained mesh floor (open).** In the context of a retained slot, with `T`, `c`, `w`, `B`, `t`
as in the module doc and `M = meshSize q J t`: the derivation of `meshFloor`, the floor
`|T(c + (15/8) u_k)| ≥ 3 · 2^{-(t+1)}` at every node `u_k` (`k < (2M+1)²`) of the grid of spacing
`1/M` with `|u_k| ≤ 1` and `|w − u_k| ≤ 1/B + 1/M`. -/
def RetainedMeshFloor (Γ : List (Fm PTm n)) (N y q : PTm n) : Prop :=
  let Q := lift q
  let J := reportJT Q (lift y)
  let L := reportLT (lift N)
  let H := J+num 8
  let S := scaleS Q (lift y) (lift N)
  slotContext Γ N y q ⊢[PRAAx] meshFloor Q (var 0) J (reportSplitStage Q J L) (vertexCenter J S H row)
    (vertexQuery S column) (unit (separationPrecision L))

/-- **The floor at the selected roots from the mesh floor.** -/
theorem root_floor_of_mesh_floor {Γ : List (Fm PTm n)} (N y q : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hN : Γ ⊢[PRAAx] le (num 100) N) (hy : Γ ⊢[PRAAx] le (num 100) y)
    (floor : RetainedMeshFloor Γ N y q) : RetainedRootFloor Γ N y q := by
  obtain ⟨hq₃, -, hb₃, -, hS₃, -, -, hj₃⟩ := slot_facts N y q hq hN hy
  exact root_floor_of_mesh (lift q) (var 0) (reportJT (lift q) (lift y))
    (reportSplitStage (lift q) (reportJT (lift q) (lift y)) (reportLT (lift N)))
    (scaleS (lift q) (lift y) (lift N)) (scaleH (lift q) (lift y)) row
    (vertexQuery (scaleS (lift q) (lift y) (lift N)) column)
    (unit (separationPrecision (reportLT (lift N))))
    hq₃ hb₃ hS₃ (le_refl _) (le_congr (.eqRefl _) (by ipra_ring) hj₃) (unit_positive _) floor

/-- **The retained root guard from the mesh floor.** -/
theorem root_guard_of_mesh_floor {Γ : List (Fm PTm n)} (N y q : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hN : Γ ⊢[PRAAx] le (num 100) N) (hy : Γ ⊢[PRAAx] le (num 100) y)
    (floor : RetainedMeshFloor Γ N y q) : RetainedRootGuard Γ N y q :=
  root_guard_of_root_floor N y q hq hN hy (root_floor_of_mesh_floor N y q hq hN hy floor)

/-- **Retained slot contract from the mesh floor.** -/
theorem slot_goal_of_mesh_floor {Γ : List (Fm PTm n)} (N y q : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hN : Γ ⊢[PRAAx] le (num 100) N) (hy : Γ ⊢[PRAAx] le (num 100) y)
    (floor : RetainedMeshFloor Γ N y q) : RetainedSlotGoal Γ N y q :=
  slot_goal_of_guard N y q hq hN hy (root_guard_of_mesh_floor N y q hq hN hy floor)

/-- **Retained vertex contract from the mesh floor.** -/
theorem vertex_goal_of_mesh_floor {Γ : List (Fm PTm n)} (N y q : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hN : Γ ⊢[PRAAx] le (num 100) N) (hy : Γ ⊢[PRAAx] le (num 100) y)
    (floor : RetainedMeshFloor Γ N y q) : RetainedVertexGoal Γ N y q :=
  vertices_of_slots N y q (slot_goal_of_mesh_floor N y q hq hN hy floor)

/-- The root guards at the two cutoffs of the divisor context from the two mesh floors. -/
theorem root_guards_of_mesh_floors
    (floorN : RetainedMeshFloor divisorContext reportCutoff reportCutoff divisor)
    (floor2N : RetainedMeshFloor divisorContext reportCutoff (two*reportCutoff) divisor) :
    RetainedRootGuard divisorContext reportCutoff reportCutoff divisor ∧
      RetainedRootGuard divisorContext reportCutoff (two*reportCutoff) divisor := by
  have hq := CompletionInput.divisor_pos
  have hN := CompletionInput.cutoff_ge
  have h2N : divisorContext ⊢[PRAAx] le (num 100) (two*reportCutoff) :=
    le_trans hN (le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right reportCutoff Common.one_le_two))
  exact ⟨root_guard_of_mesh_floor _ _ _ hq hN hN floorN,
    root_guard_of_mesh_floor _ _ _ hq hN h2N floor2N⟩

/-- **The two retained contracts of the final assembly from the two mesh floors.** -/
theorem retained_reports_of_mesh_floors
    (floorN : RetainedMeshFloor divisorContext reportCutoff reportCutoff divisor)
    (floor2N : RetainedMeshFloor divisorContext reportCutoff (two*reportCutoff) divisor) :
    RetainedSlotGoal divisorContext reportCutoff reportCutoff divisor ∧
      RetainedSlotGoal divisorContext reportCutoff (two*reportCutoff) divisor := by
  have g := root_guards_of_mesh_floors floorN floor2N
  exact RetainedVertexCapGoal.retained_reports_of_guards g.1 g.2

/-- **The closed judgment from four finite node floors.** The source node floor of the principal
character and the mesh floor of the retained characters, each at the cutoffs `N` and `2N`, give
`[] ⊢ RiemannIPRA.GRH`. -/
theorem grh_of_mesh_floors
    (floorN : SourceNodeFloor divisorContext reportCutoff reportCutoff divisor)
    (floor2N : SourceNodeFloor divisorContext reportCutoff (two*reportCutoff) divisor)
    (retainedN : RetainedMeshFloor divisorContext reportCutoff reportCutoff divisor)
    (retained2N : RetainedMeshFloor divisorContext reportCutoff (two*reportCutoff) divisor) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Riemann.RiemannIPRA.GRH :=
  CompletionFrontier.grh_of_floors_and_guards floorN floor2N
    (root_guards_of_mesh_floors retainedN retained2N).1
    (root_guards_of_mesh_floors retainedN retained2N).2

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedMeshFloorGoal
