import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHLargeValueNode
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OffAxisTop

/-!
# The frontier of `RiemannIPRA.RH`: the endpoint composed with the continuation

`RHLargeValueNode.rh_of_refutation` derives `[] ⊢ RiemannIPRA.RH` from two refutations
`largeValueNode N y :: exclusionContext unitContext N y 1 ⊢ ⊥`, at `N = n = t + 100` and
`y ∈ {n, 2n}`. That context (`failedNode unitContext N y` below) is the context of a node of the
remaining region at which the source floor fails, together with the large value found there: a
point `w` of the horizontal segment from `1 + it` to the node with `P(w) ≠ 0` and
`|P'(w)/P(w)| ≥ 985/3`, `P` the stored table of `(s - 1) ζ(s)`.

`OffAxisTop.node_join_contradiction_germ` derives EVERY formula of a context from the hypotheses of
the node-source continuation, for an arbitrary context and an arbitrary datum term `x` of it.
This module composes the two.

* `exclusion_of_continuation`: for an arbitrary context `Γ` and terms `N`, `y` with `Γ ⊢ 100 ≤ N`:
  if the hypotheses of the continuation are derivable in `failedNode Γ N y`, then
  `SourceFloorExclusion Γ N y`.
* `rh_of_continuation`: `[] ⊢[PRAAx] RiemannIPRA.RH`, if for each of the two ordinates
  `o ∈ {single, double}` (`y = n`, `y = 2n`) the hypotheses of the continuation are derivable in
  `rhNode o = failedNode unitContext n (o.term)`.
* `scalar_at_packed`: `scalarAt (packed t) (datum k) ≐ t`: with the datum `x = datum k` that packs
  the variables of the context (`RHLargeValuePacking`), every term `t` of the context is the value
  at the datum of the program `packed t`.

## Arities

No adapter is needed. The continuation is stated for a context over any number of variables, its
datum `x` and the terms `B`, `Q`, `z` are terms of that context, and the grid `g`, the
configuration `s₀` and the programs `M c T P phase G'` are closed programs (`PTm 1`, `PTm 2`,
`PTm 3`) evaluated at `x`. Here the context is over the four variables `var 0` (the index of the
sample in the chart list), `var 1` (the row), `var 2` (the column) and `var 3` (the variable `t` of
the endpoint, `n = t + 100`), and all parameters are Lean-level parameters, chosen separately for
each ordinate. A parameter that must depend on the node (the modulus, the twist, the stage count,
the test point: all are chosen after the failed floor) reads the node through the datum: by
`scalar_at_packed`, with `x = datum 3` a field `packed t` of `g` or `s₀` has the value `t` at `x`
for any term `t` of the context, in particular for terms built from the search index of the large
value.

## The hypotheses of `rh_of_continuation`, for each ordinate `o`

All are derivations in the context `rhNode o`; the notation is that of `NodeJoinTop`.

(A) The determinant side.
* `scalar`: at the packed input `(k_i, x)` of every node `i` of the node window `W(x)`, the scalar
  inequality `T ≤ W + 11·U` of the cofinal near bound at the fixed order `j + 1`
  (`ScalarElevenCofinal.scalarAtCutoff11`), for the configuration `s₀` and the program `M`.
  OPEN ANALYSIS. It is finitely many inequalities (the nodes of one window), at cutoffs above the
  fixed floor, to be produced by the determinant branch
  (`ScalarElevenProducer.scalar11_of_completion_ceiling` has this conclusion at one cutoff under
  its own hypotheses). The level producers of that branch ask `18480 ∣ leftModulus(s₀)` and
  `leftModulus(s₀) ∣ 2(twist + 1)` (`SelectedLevelFinalPrime.selected_level_at_pi_bracket`), so the
  configuration is not at the modulus one of the endpoint.

(B) The L-function side.
* `germsPos`: the germ inputs of the stages `0 < t < T(x)` of the real chain: lengths, canonical
  coefficients, the cap `c(t, x)` on the disk of radius 32, the overlap with the next germ;
* `hC₁`, `overlap`: the length of the stage-one germ and its overlap with the stage-zero buffer;
* `hC`, `hcan`, `germ`: the germ of the stage `T(x)`: length, canonical coefficients, the cap `B`
  on the disk of radius four;
* `hc`: the phases of the window of the stage `T(x)` have norm at most one;
* `test`: the off-axis test `OffAxisTest.germTest`: `|Q(z)| ≥ 2(B+1)+3` for a germ `Q` at a point
  `z`, and the rotated window of the stage `T(x)` at displacement one within one of `Q(z)`.
  OPEN ANALYSIS, all of (B): the germs `G'` are those of the continued transform along the real
  chain, and nothing here produces them. `hc` alone is satisfiable (any program of phases of norm
  at most one), but the phases are fixed by `test`. `test` is where the zero enters: its lower
  bound is to be derived from the large value `largeValueNode N y` of the context, which no proof
  of this module reads; its agreement clause is the identity of the continued transform with a
  window off the real axis (`TailBlocksTest`).

(C) Guards and lower bounds on free fields.
* `srcF`, `srcG`: the source guards of `s₀` at `x`: left and right modulus at least one, the twist
  an odd prime coprime to each;
* `clock`: `v(x) ≤ logMin(s₀)(x)`; `unitAtNodes`: `1 ≤ M` at the nodes of `W(x)`;
* `hu`, `hv`, `hw`: shift numerator, shift denominator and kernel denominator at least one;
* `final`: the lower bound on `P(x)`; `hT`: `T(x) ≥ 1`; `hc1`: `1 ≤ c(0, x)`;
* `room`: `T(x) u w ≤ j_k · 2v'`; `margin`: `2(32u + 2) w ≤ j_k`.
  SATISFIABLE when the fields are free, as recorded in the module documentation of `NodeJoinTop`:
  `M = 1`; `logMin(s₀)`, `P`, `c` are not bounded from above by any guard; `room` and `margin` are
  lower bounds on the kernel numerator `j_k`, chosen after `T`, `u`, `v'`, `w`; the source guards
  hold for any moduli at least one and an odd prime twist coprime to them. They are hypotheses
  here because the fields are parameters; nothing here checks that the configuration which (A)
  and (B) need leaves them free.

Not proved here: every hypothesis of `rh_of_continuation` listed above remains a hypothesis, for
both ordinates; this module proves no analytic statement. The hypotheses derive every formula
(that is the content of the continuation), so they are jointly derivable only in a contradictory
context: their derivations have to use the failed floor and the large value of `rhNode o`. In
particular the following are open and are not stated as formulas here: a configuration (modulus,
twist) for which the transform that the germs continue has a pole forced by the failed floor of
`(s - 1) ζ(s)` at modulus one; the passage from `|P'(w)/P(w)| ≥ 985/3` to the lower bound of
`test`; the scalar inequality at the nodes for that configuration.
-/

set_option autoImplicit false
set_option maxHeartbeats 3200000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHAssembly

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open PrimeRemainderDyadicLaplaceQuadrature (Grid)
open PrimeRemainderLaplaceCauchyDiskCaps (canonicalCoefficients)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open PrimeRemainderLaplaceCoefficientBuffer (buffer)
open PrimeRemainderCenterName (source)
open SignedGammaWindowSelection.Grid (scalarAt)
open ActualScheduleAssembly (onSchedule)
open ActualScheduleClock (degreeProgram)
open ActualScheduleWindow (windowProgram)
open ActualScheduleFamily (stageGrid)
open MomentCapsSchedule (capLength)
open NearRowsBlockGrid (blockOrder lift liftInputs)
open NearRowsCofinal (guardRows)
open FinitePolePilotBox (phaseBounds)
open FinitePolePilotChain (diskCap)
open FinitePolePilotTransfer (chartOverlap)
open WideCapAssembly (wideGermInputs)
open ChartRecentringGuard (constantCap capAt lengthSum)
open SlackScheduleProgram (slackOffset)
open SlackScheduleStage (kernelRoom)
open ContinuationAssembly (contDemand nextDemand)
open NodeSourceWindow (fixedGrid)
open NodeJoinMass (nodeJoinStage nodeJoinWeight nodeJoinArgument nodeNorm)
open NodeJoinTop (nodeWindow nodeSelfGerm nodeStageOne)
open ScalarElevenCofinal (scalarAtCutoff11)
open OffAxisTest (germTest)
open OffAxisTop (node_join_contradiction_germ)
open RHEndpoint (cutoff_ge)
open RHEndpointUnit (cutoff unitContext)
open RHSourceFloorExclusion (exclusionContext SourceFloorExclusion)
open RHLargeValueNode (largeValueNode exclusion_of_refutation rh_of_refutation)
open RHLargeValuePacking (datum packed packed_at)

/-! ### The datum of the context -/

section Datum

variable {k : ℕ} {Γ : List (Fm PTm (k+1))}

/-- Reading a program at a datum is the instance of the program. -/
theorem scalar_at_eq_inst1 {n : ℕ} (t : PTm 1) (x : PTm n) : scalarAt t x = inst1 t x := by
  have h : (fun _ => x : Fin 1 → PTm n) = ![x] :=
    funext fun i => (Matrix.cons_val_fin_one x ![] i).symm
  simp only [scalarAt, inst1, h]

/-- **Every term of the context is a field at the packed datum**: `packed t` read at `datum k`
is `t`. -/
theorem scalar_at_packed (t : PTm (k+1)) : Γ ⊢[PRAAx] scalarAt (packed t) (datum k) ≐ t := by
  rw [scalar_at_eq_inst1]
  exact packed_at t

end Datum

/-! ### One ordinate -/

section Node

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The context of a node of the remaining region at which the source floor fails, with the large
value found there (`RHLargeValueNode.largeValueNode`). -/
abbrev failedNode (Γ : List (Fm PTm n)) (N y : PTm n) : List (Fm PTm (n+3)) :=
  largeValueNode N y :: exclusionContext Γ N y one

/-- **The exclusion of the failed floor from the continuation.** If the hypotheses of
`OffAxisTop.node_join_contradiction_germ` are derivable at the nodes of the remaining region where
the floor fails, for some grid, configuration, programs and terms of that context, then the failed
floor is excluded. The hypotheses are grouped as in the module documentation. -/
theorem exclusion_of_continuation (N y : PTm n) (hN : Γ ⊢[PRAAx] le (num 100) N)
    (g : Grid) (s₀ : Inputs) (M c T P : PTm 1) (phase : PTm 2) (G' : PTm 3) (x B Q z : PTm (n+3))
    -- (A) the determinant side: the scalar inequality at the nodes
    (scalar : failedNode Γ N y ⊢[PRAAx]
      guardRows (fixedGrid g s₀) (scalarAtCutoff11 (liftInputs s₀) (lift (blockOrder g)) M)
        (nodeWindow g s₀ c T P x) x)
    -- (B) the L-function side: the germs along the real chain
    (germsPos : failedNode Γ N y ⊢[PRAAx] onSchedule (scalarAt T x) (lt zero (var 0) ⟶
      wideGermInputs (nodeSelfGerm g s₀ c T P G') (constantCap c) (contDemand g c) (var 0)
        (nextDemand g c T P x) (Syn.shift x)))
    (hC₁ : failedNode Γ N y ⊢[PRAAx] length (inst3 G' (succ zero) (nodeStageOne g c T P x) x) ≐
      succ (inst3 degreeProgram (succ zero) (nodeStageOne g c T P x) x))
    (overlap : failedNode Γ N y ⊢[PRAAx] chartOverlap (inst3 G' (succ zero) (nodeStageOne g c T P x) x)
      (buffer (nodeJoinWeight (nodeNorm g s₀) g s₀ c T P) (nodeJoinArgument g s₀ c T P)
        (inst3 degreeProgram zero (ap3 (contDemand g c) zero (nodeStageOne g c T P x) x) x)
        (inst3 (windowProgram (nodeJoinStage g s₀ c T P) (constantCap c)) zero
          (ap3 (contDemand g c) zero (nodeStageOne g c T P x) x) x)
        (pairT zero x)) (nodeStageOne g c T P x+two))
    (hC : failedNode Γ N y ⊢[PRAAx]
      length (inst3 (nodeSelfGerm g s₀ c T P G') (scalarAt T x) (scalarAt P x) x) ≐
        succ (inst3 degreeProgram (scalarAt T x) (scalarAt P x) x))
    (hcan : failedNode Γ N y ⊢[PRAAx]
      canonicalCoefficients (inst3 (nodeSelfGerm g s₀ c T P G') (scalarAt T x) (scalarAt P x) x)
        (inst3 degreeProgram (scalarAt T x) (scalarAt P x) x)
        (succ (inst3 degreeProgram (scalarAt T x) (scalarAt P x) x)))
    (germ : failedNode Γ N y ⊢[PRAAx]
      diskCap (inst3 (nodeSelfGerm g s₀ c T P G') (scalarAt T x) (scalarAt P x) x) (num 4) one B one)
    -- (B) the L-function side: the phases and the off-axis test on the continued germ
    (hc : failedNode Γ N y ⊢[PRAAx] phaseBounds phase
      (inst3 (windowProgram (nodeJoinStage g s₀ c T P) (constantCap c)) (scalarAt T x) (scalarAt P x) x)
      (pairT (scalarAt T x) x))
    (test : failedNode Γ N y ⊢[PRAAx]
      germTest phase (nodeJoinWeight (nodeNorm g s₀) g s₀ c T P) (nodeJoinArgument g s₀ c T P)
        (inst3 (windowProgram (nodeJoinStage g s₀ c T P) (constantCap c)) (scalarAt T x) (scalarAt P x) x)
        (succ (inst3 degreeProgram (scalarAt T x) (scalarAt P x) x)) (pairT (scalarAt T x) x) Q z B)
    -- (C) guards and lower bounds on free fields
    (srcF : failedNode Γ N y ⊢[PRAAx] source (scalarAt s₀.leftModulus x) (scalarAt s₀.twist x))
    (srcG : failedNode Γ N y ⊢[PRAAx] source (scalarAt s₀.rightModulus x) (scalarAt s₀.twist x))
    (clock : failedNode Γ N y ⊢[PRAAx] le (scalarAt g.gridClock x) (scalarAt s₀.logMin x))
    (unitAtNodes : failedNode Γ N y ⊢[PRAAx]
      guardRows (fixedGrid g s₀) (le one M) (nodeWindow g s₀ c T P x) x)
    (hu : failedNode Γ N y ⊢[PRAAx] le one (scalarAt g.shiftNumerator x))
    (hv : failedNode Γ N y ⊢[PRAAx] le one (scalarAt g.shiftDenominator x))
    (hw : failedNode Γ N y ⊢[PRAAx] le one (scalarAt g.kernelDenominator x))
    (final : failedNode Γ N y ⊢[PRAAx]
      le (num 5*(num 52+num 4*lengthSum (capAt c x)+slackOffset (stageGrid g) (capLength c) x))
        (scalarAt P x))
    (room : failedNode Γ N y ⊢[PRAAx] kernelRoom g (scalarAt T x) x)
    (hT : failedNode Γ N y ⊢[PRAAx] lt zero (scalarAt T x))
    (margin : failedNode Γ N y ⊢[PRAAx]
      le (two*(num 32*scalarAt g.shiftNumerator x+two)*scalarAt g.kernelDenominator x)
        (scalarAt g.kernelNumerator x))
    (hc1 : failedNode Γ N y ⊢[PRAAx] le one (inst2 (constantCap c) zero x)) :
    SourceFloorExclusion Γ N y :=
  exclusion_of_refutation N y hN
    (node_join_contradiction_germ g s₀ M c T P phase G' x B Q z Fm.bot srcF srcG clock unitAtNodes
      scalar germsPos hC₁ overlap hC hcan germ hc test hu hv hw final room hT margin hc1)

end Node

/-! ### The two ordinates of the endpoint -/

/-- The two report ordinates of the endpoint: `y = n` and `y = 2n`, `n = t + 100`. -/
inductive Ordinate
  | single
  | double

/-- The term of an ordinate: `cutoff`, `2·cutoff`. -/
def Ordinate.term : Ordinate → PTm 1
  | .single => cutoff
  | .double => two*cutoff

/-- The failed-floor context of the endpoint at an ordinate: over `var 0` (index of the sample),
`var 1` (row), `var 2` (column), `var 3` (the variable `t` of the endpoint). -/
abbrev rhNode (o : Ordinate) : List (Fm PTm (1+3)) := failedNode unitContext cutoff o.term

/-- **`RiemannIPRA.RH` from the continuation at the nodes of the remaining region.** For each of
the two ordinates `o`, with a grid `g o`, a configuration `s₀ o`, programs `M o`, `c o`, `T o`,
`P o`, `phase o`, `G' o` and terms `x o`, `B o`, `Q o`, `z o` of the failed-floor context
`rhNode o`: if the hypotheses (A), (B), (C) of the node-source continuation with the off-axis test
are derivable in `rhNode o`, then `[] ⊢ RiemannIPRA.RH`. -/
theorem rh_of_continuation
    (g : Ordinate → Grid) (s₀ : Ordinate → Inputs) (M c T P : Ordinate → PTm 1)
    (phase : Ordinate → PTm 2) (G' : Ordinate → PTm 3) (x B Q z : Ordinate → PTm (1+3))
    -- (A) the determinant side: the scalar inequality at the nodes
    (scalar : ∀ o, rhNode o ⊢[PRAAx]
      guardRows (fixedGrid (g o) (s₀ o))
        (scalarAtCutoff11 (liftInputs (s₀ o)) (lift (blockOrder (g o))) (M o))
        (nodeWindow (g o) (s₀ o) (c o) (T o) (P o) (x o)) (x o))
    -- (B) the L-function side: the germs along the real chain
    (germsPos : ∀ o, rhNode o ⊢[PRAAx] onSchedule (scalarAt (T o) (x o)) (lt zero (var 0) ⟶
      wideGermInputs (nodeSelfGerm (g o) (s₀ o) (c o) (T o) (P o) (G' o)) (constantCap (c o))
        (contDemand (g o) (c o)) (var 0) (nextDemand (g o) (c o) (T o) (P o) (x o)) (Syn.shift (x o))))
    (hC₁ : ∀ o, rhNode o ⊢[PRAAx]
      length (inst3 (G' o) (succ zero) (nodeStageOne (g o) (c o) (T o) (P o) (x o)) (x o)) ≐
        succ (inst3 degreeProgram (succ zero) (nodeStageOne (g o) (c o) (T o) (P o) (x o)) (x o)))
    (overlap : ∀ o, rhNode o ⊢[PRAAx]
      chartOverlap (inst3 (G' o) (succ zero) (nodeStageOne (g o) (c o) (T o) (P o) (x o)) (x o))
        (buffer (nodeJoinWeight (nodeNorm (g o) (s₀ o)) (g o) (s₀ o) (c o) (T o) (P o))
          (nodeJoinArgument (g o) (s₀ o) (c o) (T o) (P o))
          (inst3 degreeProgram zero
            (ap3 (contDemand (g o) (c o)) zero (nodeStageOne (g o) (c o) (T o) (P o) (x o)) (x o)) (x o))
          (inst3 (windowProgram (nodeJoinStage (g o) (s₀ o) (c o) (T o) (P o)) (constantCap (c o))) zero
            (ap3 (contDemand (g o) (c o)) zero (nodeStageOne (g o) (c o) (T o) (P o) (x o)) (x o)) (x o))
          (pairT zero (x o)))
        (nodeStageOne (g o) (c o) (T o) (P o) (x o)+two))
    (hC : ∀ o, rhNode o ⊢[PRAAx]
      length (inst3 (nodeSelfGerm (g o) (s₀ o) (c o) (T o) (P o) (G' o))
          (scalarAt (T o) (x o)) (scalarAt (P o) (x o)) (x o)) ≐
        succ (inst3 degreeProgram (scalarAt (T o) (x o)) (scalarAt (P o) (x o)) (x o)))
    (hcan : ∀ o, rhNode o ⊢[PRAAx]
      canonicalCoefficients
        (inst3 (nodeSelfGerm (g o) (s₀ o) (c o) (T o) (P o) (G' o))
          (scalarAt (T o) (x o)) (scalarAt (P o) (x o)) (x o))
        (inst3 degreeProgram (scalarAt (T o) (x o)) (scalarAt (P o) (x o)) (x o))
        (succ (inst3 degreeProgram (scalarAt (T o) (x o)) (scalarAt (P o) (x o)) (x o))))
    (germ : ∀ o, rhNode o ⊢[PRAAx]
      diskCap (inst3 (nodeSelfGerm (g o) (s₀ o) (c o) (T o) (P o) (G' o))
          (scalarAt (T o) (x o)) (scalarAt (P o) (x o)) (x o)) (num 4) one (B o) one)
    -- (B) the L-function side: the phases and the off-axis test on the continued germ
    (hc : ∀ o, rhNode o ⊢[PRAAx] phaseBounds (phase o)
      (inst3 (windowProgram (nodeJoinStage (g o) (s₀ o) (c o) (T o) (P o)) (constantCap (c o)))
        (scalarAt (T o) (x o)) (scalarAt (P o) (x o)) (x o))
      (pairT (scalarAt (T o) (x o)) (x o)))
    (test : ∀ o, rhNode o ⊢[PRAAx]
      germTest (phase o) (nodeJoinWeight (nodeNorm (g o) (s₀ o)) (g o) (s₀ o) (c o) (T o) (P o))
        (nodeJoinArgument (g o) (s₀ o) (c o) (T o) (P o))
        (inst3 (windowProgram (nodeJoinStage (g o) (s₀ o) (c o) (T o) (P o)) (constantCap (c o)))
          (scalarAt (T o) (x o)) (scalarAt (P o) (x o)) (x o))
        (succ (inst3 degreeProgram (scalarAt (T o) (x o)) (scalarAt (P o) (x o)) (x o)))
        (pairT (scalarAt (T o) (x o)) (x o)) (Q o) (z o) (B o))
    -- (C) guards and lower bounds on free fields
    (srcF : ∀ o, rhNode o ⊢[PRAAx]
      source (scalarAt (s₀ o).leftModulus (x o)) (scalarAt (s₀ o).twist (x o)))
    (srcG : ∀ o, rhNode o ⊢[PRAAx]
      source (scalarAt (s₀ o).rightModulus (x o)) (scalarAt (s₀ o).twist (x o)))
    (clock : ∀ o, rhNode o ⊢[PRAAx] le (scalarAt (g o).gridClock (x o)) (scalarAt (s₀ o).logMin (x o)))
    (unitAtNodes : ∀ o, rhNode o ⊢[PRAAx]
      guardRows (fixedGrid (g o) (s₀ o)) (le one (M o))
        (nodeWindow (g o) (s₀ o) (c o) (T o) (P o) (x o)) (x o))
    (hu : ∀ o, rhNode o ⊢[PRAAx] le one (scalarAt (g o).shiftNumerator (x o)))
    (hv : ∀ o, rhNode o ⊢[PRAAx] le one (scalarAt (g o).shiftDenominator (x o)))
    (hw : ∀ o, rhNode o ⊢[PRAAx] le one (scalarAt (g o).kernelDenominator (x o)))
    (final : ∀ o, rhNode o ⊢[PRAAx]
      le (num 5*(num 52+num 4*lengthSum (capAt (c o) (x o))+
          slackOffset (stageGrid (g o)) (capLength (c o)) (x o)))
        (scalarAt (P o) (x o)))
    (room : ∀ o, rhNode o ⊢[PRAAx] kernelRoom (g o) (scalarAt (T o) (x o)) (x o))
    (hT : ∀ o, rhNode o ⊢[PRAAx] lt zero (scalarAt (T o) (x o)))
    (margin : ∀ o, rhNode o ⊢[PRAAx]
      le (two*(num 32*scalarAt (g o).shiftNumerator (x o)+two)*scalarAt (g o).kernelDenominator (x o))
        (scalarAt (g o).kernelNumerator (x o)))
    (hc1 : ∀ o, rhNode o ⊢[PRAAx] le one (inst2 (constantCap (c o)) zero (x o))) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Riemann.RiemannIPRA.RH := by
  have refute : ∀ o, rhNode o ⊢[PRAAx] Fm.bot := fun o =>
    node_join_contradiction_germ (g o) (s₀ o) (M o) (c o) (T o) (P o) (phase o) (G' o) (x o) (B o)
      (Q o) (z o) Fm.bot (srcF o) (srcG o) (clock o) (unitAtNodes o) (scalar o) (germsPos o) (hC₁ o)
      (overlap o) (hC o) (hcan o) (germ o) (hc o) (test o) (hu o) (hv o) (hw o) (final o) (room o)
      (hT o) (margin o) (hc1 o)
  exact rh_of_refutation (refute .single) (refute .double)

#print axioms scalar_at_packed
#print axioms exclusion_of_continuation
#print axioms rh_of_continuation

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHAssembly
