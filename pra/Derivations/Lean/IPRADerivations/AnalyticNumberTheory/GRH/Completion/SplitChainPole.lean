import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SplitChainAnchored
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.AnchoredChainStage

/-!
# The anchored pole contradiction

Notation of `SplitChainAnchored` and `KernelExpPole`. The base grid `g` has at the datum `x` the dyadic
clock `v`, the denominator `b = 2^v`, the offset `o`, the log clock `p`, the shift `u/v'`; the anchor
is `2^r b`, `g' = anchorGrid g r`. The quadrature of the stage `t` has the nodes `n_i = b + o + i`, the
weights `w_i(t) = ρ_i · (1/n_i) · κ'_i(J_t)` (density and Jacobian of `stageGrid g`, i.e. read at
`n_i/b`; kernel `κ'(J) = sample(q, n_i, 2^r b, J, W)` measured from the anchor) and the arguments
`a'_i = (u/v') logPoint(n_i, 2^r b, m', H)` measured from the anchor. Write
`D = demand (constantCap c) (taylorSlack (constantCap c) (stageGrid g) (capLength c))`,
`k_t = horizon D T P (t+1) x`, `p_t = D(t,k_t,x)`,
`M_(t+1) = windowProgram (anchoredStage g r) (constantCap c) (t+1,k_t,x)`, `d_t = degreeProgram(t,p_t,x)`,
`d'_t = degreeProgram(t+1,k_t,x)`, `s_t = nodePrecision (capLength c) k_t d'_t x`,
`R_t = taylorRadius (constantCap c) (anchoredStage g r) t k_t x` (equal by `rfl` to the radius of the
unanchored stage family).

Proved here, as object derivations for free terms:

* `anchored_recentring_of_log`: at one stage, the per-node kernel recentring of the anchored weights
  at the precision `s` from the density inputs of `stageGrid g` on the anchored window, the guards of
  `stageGrid g` (only `1 ≤ u` is used), `clockRoom`, `anchorRoom`, the non-saturation, and the
  anchored inputs `logGuard g' M_(t+1) R (s+1) x`, `windowLog g' M_(t+1) t d (s+1) x`
  (`AnchoredChainStage.anchored_stage_exp_of_log` followed by
  `SplitChainAnchored.anchored_node_recentring`);
* `anchored_pole_contradiction`: the analogue of `KernelExpPole.representative_stage_pole_contradiction`
  for the anchored quadrature: every formula `φ` from the hypotheses below.

Hypotheses of `anchored_pole_contradiction`, by group (all explicit arguments; none is proved here):

(i) density (of the UNANCHORED stage family `stageGrid g`, on the ANCHORED windows): `density`, on the
  schedule, `sourceReady (stageGrid g) (t,x)` and `nearRows (stageGrid g) N_t (t,x)` with
  `N_t = windowProgram (anchoredStage g r) (constantCap c) (t, p_t, x)`; `hs`, `hn` the same at the
  stage `T(x)` with the window of the demand `P`;
(ii) germs: `germs` (the wide germ inputs on the schedule), `hC₀`, `initial` (stage zero, for the
  anchored weights and arguments), `hC`, `hcan`, `germ` (stage `T`);
(iii) node comparison at the anchor: `nodes`, at every stage `t < T(x)`, under the non-saturation
  `kernelUnsaturated g t x` and the observation of the stage (coefficient table of the anchored
  quadrature), `windowLog g' M_(t+1) t d_t (s_t+1) x`; and `logGuards`,
  `logGuard g' M_(t+1) R_t (s_t+1) x`, i.e. `1 ≤ v'`, `m' (n_(M_(t+1)) + 2^r b) ≤ H` and
  `3^(R_t+1) · 8u · 2^(s_t+2) ≤ 2^(p∸(v+r)) · 2v'`;
(iv) the pole test: `hc` (phase bounds) and `witness` (the lower bound `2B+3` of the phase-modulated
  anchored quadrature at the stage `T`);
(v) guards: `guards` (`gridGuards (stageGrid g)` on the schedule: stage-free clocks and shift,
  `1 ≤ u`, the horizon inequality), `anchorRoom g r x` (`room`: `2^r b ≤ b + o ≤ 2 · 2^r b`, in place of
  `offsetRoom`), `clockRoom g r x` (`clock`: `v + r ≤ p`), `saturation` (`T u w ≤ j · 2v'`), `final`
  (the lower bound on `P`).

Compared with `representative_stage_pole_contradiction`: `offset` (`o ≤ b`) is replaced by `room`
and `clock`; the node and log inputs are those of the anchored grid `g'`; the density inputs are
those of the unanchored stage family read on the anchored windows.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SplitChainPole

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.BackwardDemand (horizon)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalFiniteSum (sum)
open GaussianRationalLowerBounds (lower)
open PrimeRemainderLaplaceCoefficientBuffer (buffer)
open PrimeRemainderDyadicLaplaceQuadrature (Grid nearRows sourceReady)
open PrimeRemainderLaplaceCauchyDiskCaps (canonicalCoefficients)
open SignedGammaWindowSelection.Grid (scalarAt)
open ActualScheduleAssembly (densityInputs onSchedule)
open ActualScheduleClock (demand degreeProgram tail)
open ActualScheduleWindow (windowProgram gridGuards)
open ActualScheduleFamily (stageGrid at_stage)
open FinitePolePilotBox (phaseBody phaseBounds)
open FinitePolePilotChain (diskCap)
open FinitePolePilotDisk (innerAgreement)
open FinitePolePilotIteration (stageObservation)
open WideCapAssembly (wideGermInputs)
open ChartRecentringGuard (constantCap capAt subst_capAt lengthSum)
open KernelNodesReduction (nodeKernelRecentring)
open SlackScheduleProgram (taylorSlack taylorRadius slackOffset nodePrecision)
open SlackScheduleStage (kernelRoom kernelUnsaturated)
open MomentCapsSchedule (capLength)
open KernelExpLog (logGuard windowLog)
open AnchoredChainGrid (anchorGrid anchorRoom subst_anchorRoom clockRoom subst_clockRoom anchoredStage
  anchoredWeightBody anchoredArgumentBody)
open AnchoredChainStage (anchored_stage_exp_of_log)
open SplitChainAnchored (anchored_node_recentring anchored_capped_pole_contradiction)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- One stage of the anchored quadrature: the per-node kernel recentring at the precision `s` from
the comparison of the anchored representative with the named logarithm at the anchor. -/
theorem anchored_recentring_of_log (g : Grid) (r : PTm 1) (cap : PTm 2) (ℓ : PTm 1) (t k x A : PTm n)
    (density : Γ ⊢[PRAAx] densityInputs (stageGrid g) (windowProgram (anchoredStage g r) cap)
      (demand cap (taylorSlack cap (stageGrid g) ℓ)) t k x)
    (guards : Γ ⊢[PRAAx] gridGuards (stageGrid g) A t x)
    (hc : Γ ⊢[PRAAx] clockRoom g r x) (room : Γ ⊢[PRAAx] anchorRoom g r x)
    (sat : Γ ⊢[PRAAx] kernelUnsaturated g t x)
    (guard : Γ ⊢[PRAAx] logGuard (anchorGrid g r) (inst3 (windowProgram (anchoredStage g r) cap) (succ t) k x)
      (taylorRadius cap (anchoredStage g r) t k x) (succ (nodePrecision ℓ k (inst3 degreeProgram (succ t) k x) x)) x)
    (log : Γ ⊢[PRAAx] windowLog (anchorGrid g r) (inst3 (windowProgram (anchoredStage g r) cap) (succ t) k x) t
      (inst3 degreeProgram t (ap3 (demand cap (taylorSlack cap (stageGrid g) ℓ)) t k x) x)
      (succ (nodePrecision ℓ k (inst3 degreeProgram (succ t) k x) x)) x) :
    Γ ⊢[PRAAx] nodeKernelRecentring (anchoredWeightBody g r) (anchoredArgumentBody g r)
      (inst3 (windowProgram (anchoredStage g r) cap) (succ t) k x)
      (inst3 degreeProgram t (ap3 (demand cap (taylorSlack cap (stageGrid g) ℓ)) t k x) x)
      (inst3 degreeProgram (succ t) k x)
      (pairT t x) (pairT (succ t) x)
      (nodePrecision ℓ k (inst3 degreeProgram (succ t) k x) x) := by
  have pos : Γ ⊢[PRAAx] le one (scalarAt g.shiftNumerator x) :=
    le_congr (.eqRefl _) (at_stage g.shiftNumerator t x) guards.andE₂.andE₁
  have exp := anchored_stage_exp_of_log g r cap (taylorSlack cap (stageGrid g) ℓ) t k x _ _ density pos hc room
    sat guard log
  exact anchored_node_recentring g r cap ℓ t k x density pos hc room exp

/-- **The anchored pole contradiction**: `KernelExpPole.representative_stage_pole_contradiction` for
the quadrature recentred at the anchor `2^r b`, with `anchorRoom` and `clockRoom` in place of
`offsetRoom`, the node inputs of the anchored grid and the density inputs of the unanchored stage
family on the anchored windows. -/
theorem anchored_pole_contradiction (g : Grid) (r : PTm 1) (phase : PTm 2) (c : PTm 1) (G : PTm 3)
    (T P x B : PTm n) (φ : Fm PTm n)
    (density : Γ ⊢[PRAAx] onSchedule T
      (densityInputs (stageGrid g) (windowProgram (anchoredStage g r) (constantCap c)) (demand (constantCap c) (taylorSlack (constantCap c) (stageGrid g) (capLength c))) (var 0)
        (horizon (demand (constantCap c) (taylorSlack (constantCap c) (stageGrid g) (capLength c))) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x)))
    (germs : Γ ⊢[PRAAx] onSchedule T
      (wideGermInputs G (constantCap c) (demand (constantCap c) (taylorSlack (constantCap c) (stageGrid g) (capLength c))) (var 0)
        (horizon (demand (constantCap c) (taylorSlack (constantCap c) (stageGrid g) (capLength c))) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x)))
    (guards : Γ ⊢[PRAAx] onSchedule T
      (gridGuards (stageGrid g) (num 32*tail (constantCap c) (var 0) (horizon (demand (constantCap c) (taylorSlack (constantCap c) (stageGrid g) (capLength c))) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x)) (var 0) (Syn.shift x)))
    (nodes : Γ ⊢[PRAAx] onSchedule T
      (kernelUnsaturated g (var 0) (Syn.shift x) ⟶
        stageObservation (anchoredWeightBody g r) (anchoredArgumentBody g r) (windowProgram (anchoredStage g r) (constantCap c))
          degreeProgram G (var 0) (ap3 (demand (constantCap c) (taylorSlack (constantCap c) (stageGrid g) (capLength c))) (var 0) (horizon (demand (constantCap c) (taylorSlack (constantCap c) (stageGrid g) (capLength c))) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x)) (Syn.shift x) ⟶
        windowLog (anchorGrid g r)
          (inst3 (windowProgram (anchoredStage g r) (constantCap c)) (succ (var 0)) (horizon (demand (constantCap c) (taylorSlack (constantCap c) (stageGrid g) (capLength c))) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x))
          (var 0)
          (inst3 degreeProgram (var 0) (ap3 (demand (constantCap c) (taylorSlack (constantCap c) (stageGrid g) (capLength c))) (var 0) (horizon (demand (constantCap c) (taylorSlack (constantCap c) (stageGrid g) (capLength c))) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x)) (Syn.shift x))
          (succ (nodePrecision (capLength c) (horizon (demand (constantCap c) (taylorSlack (constantCap c) (stageGrid g) (capLength c))) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x))
            (inst3 degreeProgram (succ (var 0)) (horizon (demand (constantCap c) (taylorSlack (constantCap c) (stageGrid g) (capLength c))) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x))
            (Syn.shift x)))
          (Syn.shift x)))
    (logGuards : Γ ⊢[PRAAx] onSchedule T
      (logGuard (anchorGrid g r)
        (inst3 (windowProgram (anchoredStage g r) (constantCap c)) (succ (var 0)) (horizon (demand (constantCap c) (taylorSlack (constantCap c) (stageGrid g) (capLength c))) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x))
        (taylorRadius (constantCap c) (anchoredStage g r) (var 0) (horizon (demand (constantCap c) (taylorSlack (constantCap c) (stageGrid g) (capLength c))) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x))
        (succ (nodePrecision (capLength c) (horizon (demand (constantCap c) (taylorSlack (constantCap c) (stageGrid g) (capLength c))) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x))
          (inst3 degreeProgram (succ (var 0)) (horizon (demand (constantCap c) (taylorSlack (constantCap c) (stageGrid g) (capLength c))) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x))
          (Syn.shift x)))
        (Syn.shift x)))
    (room : Γ ⊢[PRAAx] anchorRoom g r x)
    (clock : Γ ⊢[PRAAx] clockRoom g r x)
    (saturation : Γ ⊢[PRAAx] kernelRoom g T x)
    (hC₀ : Γ ⊢[PRAAx] length (inst3 G zero (horizon (demand (constantCap c) (taylorSlack (constantCap c) (stageGrid g) (capLength c))) T P zero x) x) ≐
      succ (inst3 degreeProgram zero (horizon (demand (constantCap c) (taylorSlack (constantCap c) (stageGrid g) (capLength c))) T P zero x) x))
    (initial : Γ ⊢[PRAAx] innerAgreement
      (buffer (anchoredWeightBody g r) (anchoredArgumentBody g r)
        (inst3 degreeProgram zero (horizon (demand (constantCap c) (taylorSlack (constantCap c) (stageGrid g) (capLength c))) T P zero x) x)
        (inst3 (windowProgram (anchoredStage g r) (constantCap c)) zero (horizon (demand (constantCap c) (taylorSlack (constantCap c) (stageGrid g) (capLength c))) T P zero x) x)
        (pairT zero x))
      (inst3 G zero (horizon (demand (constantCap c) (taylorSlack (constantCap c) (stageGrid g) (capLength c))) T P zero x) x)
      (horizon (demand (constantCap c) (taylorSlack (constantCap c) (stageGrid g) (capLength c))) T P zero x))
    (hs : Γ ⊢[PRAAx] sourceReady (stageGrid g) (pairT T x))
    (hn : Γ ⊢[PRAAx] nearRows (stageGrid g) (inst3 (windowProgram (anchoredStage g r) (constantCap c)) T P x) (pairT T x))
    (hC : Γ ⊢[PRAAx] length (inst3 G T P x) ≐ succ (inst3 degreeProgram T P x))
    (hcan : Γ ⊢[PRAAx] canonicalCoefficients (inst3 G T P x) (inst3 degreeProgram T P x)
      (succ (inst3 degreeProgram T P x)))
    (germ : Γ ⊢[PRAAx] diskCap (inst3 G T P x) (num 4) one B one)
    (final : Γ ⊢[PRAAx] le (num 5*(num 52+num 4*lengthSum (capAt c x)+slackOffset (stageGrid g) (capLength c) x)) P)
    (hc : Γ ⊢[PRAAx] phaseBounds phase (inst3 (windowProgram (anchoredStage g r) (constantCap c)) T P x) (pairT T x))
    (witness : Γ ⊢[PRAAx] lower
      (sum (phaseBody phase (anchoredWeightBody g r) (anchoredArgumentBody g r)) (inst3 (windowProgram (anchoredStage g r) (constantCap c)) T P x)
        (pairT (succ (inst3 degreeProgram T P x)) (pairT T x)))
      (succ (two*(B+one))) one) :
    Γ ⊢[PRAAx] φ := by
  have room' : Γ.map Fm.shift ⊢[PRAAx] anchorRoom g r (Syn.shift x) := by
    simpa only [Fm.shift,subst_anchorRoom,Syn.shift] using room.shift
  have clock' : Γ.map Fm.shift ⊢[PRAAx] clockRoom g r (Syn.shift x) := by
    simpa only [Fm.shift,subst_clockRoom,Syn.shift] using clock.shift
  have hcap : Syn.shift (capAt (capLength c) x) = capAt (capLength c) (Syn.shift x) := by
    simp only [Syn.shift,subst_capAt]
  refine anchored_capped_pole_contradiction g r phase c G T P x B φ density germs guards ?_ clock saturation hC₀
    initial hs hn hC hcan germ final hc witness
  refine .allI (.impI (.impI (.impI ?_)))
  rw [hcap]
  exact anchored_recentring_of_log g r (constantCap c) (capLength c) (var 0) _ (Syn.shift x) _
    (density.allOpen.wk.wk.wk.impE Prf.hyp2) (guards.allOpen.wk.wk.wk.impE Prf.hyp2) clock'.wk.wk.wk
    room'.wk.wk.wk Prf.hyp1 (logGuards.allOpen.wk.wk.wk.impE Prf.hyp2)
    (((nodes.allOpen.wk.wk.wk.impE Prf.hyp2).impE Prf.hyp1).impE Prf.hyp0)

#print axioms anchored_recentring_of_log
#print axioms anchored_pole_contradiction

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SplitChainPole
