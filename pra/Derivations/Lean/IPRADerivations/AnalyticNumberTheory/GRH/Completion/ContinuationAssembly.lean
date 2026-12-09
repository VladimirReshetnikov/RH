import IPRADerivations.AnalyticNumberTheory.GRH.Completion.ContinuationAssemblyInputs

/-!
# One theorem for the whole finite continuation

`KernelExpPole.representative_stage_pole_contradiction` (the continuation chain) is the finite pole
contradiction on the stage family `stageGrid g₀` of a base grid `g₀`, on the slack schedule (constant
cap `c`, slack `taylorSlack`, moment-cap exponent `L = capLength c`). It takes the density inputs and
the grid guards of the schedule as hypotheses. The density chain (`SubstPairPole`) proves them for the
frozen block grid `nodesGrid g s₀ cap extra T P` from the cofinal near bound
(`ContinuationAssemblyInputs.nodes_schedule_inputs`). Here the continuation chain is instantiated at
that grid.

## The grid

The data are a grid `g`, a configuration `s₀`, and programs of the datum: the constant cap `c`, the
final stage `T`, the final demand `P` (read at the datum `x` as `T(x)`, `P(x)`) and the program `M`
of the scalar inequality. Then

* the slack `contSlack g c = taylorSlack (constantCap c) (stageGrid g) (capLength c)`. It reads only
  the shift `u/v` of its grid, which the block grid keeps, so it is also the slack of the stage family
  of the frozen grid (`cont_slack_eq`, by `rfl`): there is no circularity between the slack (which
  enters the demand bound of the block grid) and the grid;
* the saturated grid `saturatedGrid g T`: `g` with the kernel numerator `j₀ = T · u · w`
  (`w` the kernel denominator), so that the kernel stays unsaturated over the `T` stages;
* `contGrid g s₀ c T P = nodesGrid (saturatedGrid g T) s₀ (constantCap c) (contSlack g c) T P`, the
  frozen block grid of the density chain with demand bound and block floor computed from this
  schedule.

## Result

`continuation_contradiction`: from the hypotheses below, every formula `φ`. Write `g₀ = contGrid …`,
`K = demand (constantCap c) (contSlack g c)` the demand program of the schedule, `k_t` the demand
of the stage `t + 1` (the horizon of `K` from `(T(x), P(x))`), `W` the window program of the stage
family, `d_t` the degree, `s_t = nodePrecision (capLength c) k_t d_(t+1) x` the precision, and
`R_t = taylorRadius (constantCap c) (stageGrid g) t k_t x`.

(i) The determinant side (the density chain):
  * `srcF`, `srcG`: the source guards of the left and the right modulus of `s₀` at `x`;
  * `unitAtNodes`: `1 ≤ M` at the packed input `(k_i, x)` of every node `i` of the largest window;
  * `scalar`: the scalar inequality `T ≤ W + 10·U` (`scalarAtCutoff`) at the same packed inputs.

(ii) The germs:
  * `germs`: the wide germ inputs `wideGermInputs` at every stage `t < T(x)`;
  * `hC₀`, `initial`: the length of the germ of the stage zero and its agreement with the
    quadrature buffer;
  * `hC`, `hcan`, `germ`: length, canonical coefficients and disk cap `B` of the germ of the
    stage `T(x)`.

(iii) The node comparison: `nodes`, at every stage `t < T(x)`, under the non-saturation of the kernel
  and the observation of the stage, `windowLog g₀ M_(t+1) t d_t (s_t + 1) x`: the comparison of the
  sampled kernel with the truncated exponential of the named logarithm at every node.

(iv) The pole test: `hc` (phase bounds) and `witness` (the certified lower bound `2B + 3` of the
  phase-modulated quadrature at the stage `T(x)`).

(v) The arithmetic guards:
  * `hu : 1 ≤ u(x)`, `hv : 1 ≤ v(x)`: the shift of `g` is positive at the datum;
  * `offset : o₀ ≤ b₀` (`offsetRoom g₀ x`), the offset of the nodes of `g₀` is at most its dyadic
    denominator;
  * `logGuards`: at every stage `t < T(x)`, `logGuard g₀ M_(t+1) R_t (s_t + 1) x`, i.e.
    `1 ≤ v₀`, `m₀ (N_(M_(t+1)) + b₀) ≤ H₀` and `3^(R_t+1) · 8u₀ · 2^(s_t+2) ≤ 2^(p₀ ∸ c₀) · 2v₀`
    (mesh factor `m₀`, factorial horizon `H₀`, log clock `p₀`, dyadic clock `c₀` of `g₀`);
  * `final : 5 (52 + 4 lengthSum(c(x)) + 16⌈u/v⌉ + L(x)) ≤ P(x)`, the final-demand bound.

Discharged here: the density inputs, the grid guards and `sourceReady`, `nearRows` at the stage
`T(x)` (from (i) and `hu`, `hv`); the non-saturation guard `T(x) · u₀ w₀ ≤ j₀ · 2v₀` (by the choice of
`j₀`, from `hv`); the bound `5 ≤ P(x)` of the density chain is not needed.

## The offset guard is false on this grid

`offset_room_false`: `offsetRoom g₀ x` derives every formula. The frozen block grid puts its first
node at the cutoff `n₀ = 2^(e M_b)`, `e ≥ 62501`, `M_b = D + L_b + 1` with `D` the doubling budget of
the demand bound, by the offset `o₀ = b₀ (n₀ ∸ 2)`. So `continuation_contradiction` is vacuous as it
stands: the two chains do not compose. The failure is not confined to the guard. The continuation
chain bounds the half argument `a_i/2 = (u/v) ln(N_i/b₀)/2` of every node of the window of the stage
`t + 1` by `R_t = A_(t+1) + 2⌈u/v⌉` (`NodeArgumentsHarmonic.stage_half_bounded`), which is correct for
windows starting at the dyadic origin. On `g₀` already the first node has
`a_0/2 ≥ (u/v)(e M_b − 1) ln 2 / 2`, and `M_b > D ≥ 2 F v/u` where `F ≥ A_(t+1)` for every `t`; so
`a_0/2 ≳ e ln 2 · F ≫ R_t`, and `halfBounded`, `logGuard` and `windowLog` all fail on `g₀`.

Not proved here: all hypotheses listed in (i)–(v) are explicit arguments. `offset` is refutable on
`contGrid` (`offset_room_false`); the remaining ones are not known to be false.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.ContinuationAssembly

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.BackwardDemand (horizon)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalFiniteSum (sum)
open GaussianRationalLowerBounds (lower)
open PrimeRemainderLaplaceCoefficientBuffer (buffer)
open PrimeRemainderDyadicLaplaceQuadrature (Grid argumentBody weightBody)
open PrimeRemainderLaplaceCauchyDiskCaps (canonicalCoefficients)
open PrimeRemainderCenterName (source)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open ActualScheduleAssembly (onSchedule)
open ActualScheduleClock (demand degreeProgram)
open ActualScheduleWindow (windowProgram)
open ActualScheduleFamily (stageGrid)
open BlockNodesPole (nodesGrid nodesWindow scalarAtNodes)
open NearRowsCofinal (guardRows)
open FinitePolePilotBox (phaseBody phaseBounds)
open FinitePolePilotChain (diskCap)
open FinitePolePilotDisk (innerAgreement)
open FinitePolePilotIteration (stageObservation)
open WideCapAssembly (wideGermInputs)
open ChartRecentringGuard (constantCap capAt lengthSum)
open SlackScheduleProgram (taylorSlack taylorRadius slackOffset nodePrecision)
open SlackScheduleStage (kernelRoom kernelUnsaturated)
open MomentCapsSchedule (capLength)
open NodeArgumentsHarmonic (offsetRoom)
open KernelExpLog (logGuard windowLog)
open KernelExpPole (representative_stage_pole_contradiction)
open ContinuationAssemblyInputs (nodes_offset_room_false nodes_schedule_inputs)
open SignedGammaWindowSelection.Grid (scalarAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (Q.mk Γ t)

/-! ### The grid and the schedule -/

/-- `g` with the kernel numerator `j₀ = T · u · w`. -/
def saturatedGrid (g : Grid) (T : PTm 1) : Grid :=
  { g with kernelNumerator := T*(g.shiftNumerator*g.kernelDenominator) }

/-- The slack of the schedule: `taylorSlack` for the constant cap `c` and `L = capLength c`. -/
abbrev contSlack (g : Grid) (c : PTm 1) : PTm 3 := taylorSlack (constantCap c) (stageGrid g) (capLength c)

/-- The demand program of the schedule. -/
abbrev contDemand (g : Grid) (c : PTm 1) : PR 3 := demand (constantCap c) (contSlack g c)

/-- **The grid of the continuation**: the frozen block grid of the density chain for the saturated
grid, with demand bound and block floor computed from the slack schedule. -/
abbrev contGrid (g : Grid) (s₀ : Inputs) (c T P : PTm 1) : Grid :=
  nodesGrid (saturatedGrid g T) s₀ (constantCap c) (contSlack g c) T P

/-- The stage family of the grid of the continuation. -/
abbrev contStage (g : Grid) (s₀ : Inputs) (c T P : PTm 1) : Grid := stageGrid (contGrid g s₀ c T P)

/-- The window program of the stage family. -/
abbrev contWindowProgram (g : Grid) (s₀ : Inputs) (c T P : PTm 1) : PTm 3 :=
  windowProgram (contStage g s₀ c T P) (constantCap c)

/-- The largest window of the schedule (the nodes of the determinant side). -/
abbrev contWindow (g : Grid) (s₀ : Inputs) (c T P : PTm 1) (x : PTm n) : PTm n :=
  nodesWindow (saturatedGrid g T) s₀ (constantCap c) (contSlack g c) T P x

/-- Under the binder `t = var 0` of `onSchedule`: the demand `k_t` of the stage `t + 1`. -/
abbrev nextDemand (g : Grid) (c T P : PTm 1) (x : PTm n) : PTm (n+1) :=
  horizon (contDemand g c) (Syn.shift (scalarAt T x)) (Syn.shift (scalarAt P x)) (succ (var 0)) (Syn.shift x)

/-- At the stage zero: the demand of the stage zero. -/
abbrev firstDemand (g : Grid) (c T P : PTm 1) (x : PTm n) : PTm n :=
  horizon (contDemand g c) (scalarAt T x) (scalarAt P x) zero x

/-! ### Identities of programs -/

/-- The slack of the stage family of the grid of the continuation is `contSlack g c`. -/
theorem cont_slack_eq (g : Grid) (s₀ : Inputs) (c T P : PTm 1) :
    taylorSlack (constantCap c) (contStage g s₀ c T P) (capLength c) = contSlack g c := rfl

theorem cont_slack_offset_eq (g : Grid) (s₀ : Inputs) (c T P : PTm 1) (x : PTm n) :
    slackOffset (contStage g s₀ c T P) (capLength c) x = slackOffset (stageGrid g) (capLength c) x := rfl

theorem cont_radius_eq (g : Grid) (s₀ : Inputs) (c T P : PTm 1) (cap : PTm 2) (t k x : PTm n) :
    taylorRadius cap (contStage g s₀ c T P) t k x = taylorRadius cap (stageGrid g) t k x := rfl

/-! ### The arithmetic guards fixed by the grid -/

/-- **The kernel is not saturated** on the `T(x)` stages: `T(x) · u w ≤ j₀ · 2v` with `j₀ = T(x) · u w`. -/
theorem cont_saturation (g : Grid) (s₀ : Inputs) (c T P : PTm 1) (x : PTm n)
    (hv : Γ ⊢[PRAAx] le one (scalarAt g.shiftDenominator x)) :
    Γ ⊢[PRAAx] kernelRoom (contGrid g s₀ c T P) (scalarAt T x) x := by
  have e : scalarAt (T*(g.shiftNumerator*g.kernelDenominator)) x =
      scalarAt T x*(scalarAt g.shiftNumerator x*scalarAt g.kernelDenominator x) := by
    simp only [scalarAt, PTm.subst_mul]
  show Γ ⊢[PRAAx] le (scalarAt T x*(scalarAt g.shiftNumerator x*scalarAt g.kernelDenominator x))
    (scalarAt (T*(g.shiftNumerator*g.kernelDenominator)) x*(two*scalarAt g.shiftDenominator x))
  rw [e]
  ipra_le 𝔞 (scalarAt T x*(scalarAt g.shiftNumerator x*scalarAt g.kernelDenominator x))*(2*sl hv+1)

/-- **The offset guard is false on the grid of the continuation.** -/
theorem offset_room_false (g : Grid) (s₀ : Inputs) (c T P : PTm 1) (x : PTm n) (φ : Fm PTm n)
    (h : Γ ⊢[PRAAx] offsetRoom (contGrid g s₀ c T P) x) : Γ ⊢[PRAAx] φ :=
  nodes_offset_room_false (saturatedGrid g T) s₀ (constantCap c) (contSlack g c) T P x φ h

/-! ### The assembled continuation -/

/-- **The finite continuation in one theorem.** The pole contradiction of the continuation chain on
the frozen block grid of the density chain, with the density inputs and the grid guards supplied by
the cofinal near bound. Hypotheses: (i) determinant side, (ii) germs, (iii) node comparison,
(iv) pole test, (v) arithmetic guards; see the module documentation. -/
theorem continuation_contradiction (g : Grid) (s₀ : Inputs) (M c T P : PTm 1) (phase : PTm 2) (G : PTm 3)
    (x B : PTm n) (φ : Fm PTm n)
    -- (i) the determinant side
    (srcF : Γ ⊢[PRAAx] source (scalarAt s₀.leftModulus x) (scalarAt s₀.twist x))
    (srcG : Γ ⊢[PRAAx] source (scalarAt s₀.rightModulus x) (scalarAt s₀.twist x))
    (unitAtNodes : Γ ⊢[PRAAx] guardRows (contGrid g s₀ c T P) (le one M) (contWindow g s₀ c T P x) x)
    (scalar : Γ ⊢[PRAAx] scalarAtNodes (saturatedGrid g T) s₀ M (constantCap c) (contSlack g c) T P x)
    -- (ii) the germs
    (germs : Γ ⊢[PRAAx] onSchedule (scalarAt T x)
      (wideGermInputs G (constantCap c) (contDemand g c) (var 0) (nextDemand g c T P x) (Syn.shift x)))
    (hC₀ : Γ ⊢[PRAAx] length (inst3 G zero (firstDemand g c T P x) x) ≐
      succ (inst3 degreeProgram zero (firstDemand g c T P x) x))
    (initial : Γ ⊢[PRAAx] innerAgreement
      (buffer (weightBody (contStage g s₀ c T P)) (argumentBody (contStage g s₀ c T P))
        (inst3 degreeProgram zero (firstDemand g c T P x) x)
        (inst3 (contWindowProgram g s₀ c T P) zero (firstDemand g c T P x) x)
        (pairT zero x))
      (inst3 G zero (firstDemand g c T P x) x) (firstDemand g c T P x))
    (hC : Γ ⊢[PRAAx] length (inst3 G (scalarAt T x) (scalarAt P x) x) ≐
      succ (inst3 degreeProgram (scalarAt T x) (scalarAt P x) x))
    (hcan : Γ ⊢[PRAAx] canonicalCoefficients (inst3 G (scalarAt T x) (scalarAt P x) x)
      (inst3 degreeProgram (scalarAt T x) (scalarAt P x) x)
      (succ (inst3 degreeProgram (scalarAt T x) (scalarAt P x) x)))
    (germ : Γ ⊢[PRAAx] diskCap (inst3 G (scalarAt T x) (scalarAt P x) x) (num 4) one B one)
    -- (iii) the node comparison under the stage observation
    (nodes : Γ ⊢[PRAAx] onSchedule (scalarAt T x)
      (kernelUnsaturated (contGrid g s₀ c T P) (var 0) (Syn.shift x) ⟶
        stageObservation (weightBody (contStage g s₀ c T P)) (argumentBody (contStage g s₀ c T P))
          (contWindowProgram g s₀ c T P) degreeProgram G (var 0)
          (ap3 (contDemand g c) (var 0) (nextDemand g c T P x) (Syn.shift x)) (Syn.shift x) ⟶
        windowLog (contGrid g s₀ c T P)
          (inst3 (contWindowProgram g s₀ c T P) (succ (var 0)) (nextDemand g c T P x) (Syn.shift x))
          (var 0)
          (inst3 degreeProgram (var 0) (ap3 (contDemand g c) (var 0) (nextDemand g c T P x) (Syn.shift x))
            (Syn.shift x))
          (succ (nodePrecision (capLength c) (nextDemand g c T P x)
            (inst3 degreeProgram (succ (var 0)) (nextDemand g c T P x) (Syn.shift x)) (Syn.shift x)))
          (Syn.shift x)))
    -- (iv) the pole test
    (hc : Γ ⊢[PRAAx] phaseBounds phase (inst3 (contWindowProgram g s₀ c T P) (scalarAt T x) (scalarAt P x) x)
      (pairT (scalarAt T x) x))
    (witness : Γ ⊢[PRAAx] lower
      (sum (phaseBody phase (weightBody (contStage g s₀ c T P)) (argumentBody (contStage g s₀ c T P)))
        (inst3 (contWindowProgram g s₀ c T P) (scalarAt T x) (scalarAt P x) x)
        (pairT (succ (inst3 degreeProgram (scalarAt T x) (scalarAt P x) x)) (pairT (scalarAt T x) x)))
      (succ (two*(B+one))) one)
    -- (v) the arithmetic guards
    (hu : Γ ⊢[PRAAx] le one (scalarAt g.shiftNumerator x))
    (hv : Γ ⊢[PRAAx] le one (scalarAt g.shiftDenominator x))
    (offset : Γ ⊢[PRAAx] offsetRoom (contGrid g s₀ c T P) x)
    (logGuards : Γ ⊢[PRAAx] onSchedule (scalarAt T x)
      (logGuard (contGrid g s₀ c T P)
        (inst3 (contWindowProgram g s₀ c T P) (succ (var 0)) (nextDemand g c T P x) (Syn.shift x))
        (taylorRadius (constantCap c) (stageGrid g) (var 0) (nextDemand g c T P x) (Syn.shift x))
        (succ (nodePrecision (capLength c) (nextDemand g c T P x)
          (inst3 degreeProgram (succ (var 0)) (nextDemand g c T P x) (Syn.shift x)) (Syn.shift x)))
        (Syn.shift x)))
    (final : Γ ⊢[PRAAx] le (num 5*(num 52+num 4*lengthSum (capAt c x)+slackOffset (stageGrid g) (capLength c) x))
      (scalarAt P x)) :
    Γ ⊢[PRAAx] φ := by
  obtain ⟨density, guards, last⟩ := nodes_schedule_inputs (saturatedGrid g T) s₀ M (constantCap c)
    (contSlack g c) T P x srcF srcG unitAtNodes scalar hu hv
  have main := representative_stage_pole_contradiction (Γ := Γ) (contGrid g s₀ c T P) phase c G
    (scalarAt T x) (scalarAt P x) x B φ
  rw [cont_slack_eq] at main
  exact main density germs guards nodes logGuards offset (cont_saturation g s₀ c T P x hv) hC₀ initial
    last.andE₁ last.andE₂ hC hcan germ final hc witness

#print axioms cont_saturation
#print axioms offset_room_false
#print axioms continuation_contradiction

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.ContinuationAssembly
