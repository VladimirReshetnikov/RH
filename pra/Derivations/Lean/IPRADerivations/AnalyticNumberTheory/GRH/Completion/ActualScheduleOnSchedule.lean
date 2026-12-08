import IPRADerivations.AnalyticNumberTheory.GRH.Completion.ActualLaplacePole

/-!
# The continuation iterated along the backward schedule of demands only

`Foundations/BackwardDemand.transfer` and its instances
`FinitePolePilotIteration.continuation_iteration`,
`ActualLaplaceIteration.actual_continuation_iteration` take the local step as a contract for every
stage `t < T` and EVERY demand `k`. The proof of the transfer uses it only at the demands of the
backward schedule, `k = horizon D T K (t+1) x`. For the actual quadrature the difference matters:
the stage inputs `actualStageBody` contain the far-node guard, which puts the Taylor argument of
the node `Nw(t+1,k,x)` above `32 · stepTail B (k+2) > 32 k`, and the near rows of the window
`Nw(t,D(t,k,x),x) ≥ Nw(t+1,k,x)`, which keep the integer cutoffs of its nodes below the cutoff of
the arithmetic source of the grid at `(t,x)`. For a fixed datum the arguments of the admissible
nodes are bounded, so the stage inputs cannot hold for all demands `k`; they can hold for the
finitely many demands of one schedule.

This module restates the transfer and the two consumers with the local step, respectively the
stage inputs, required only on the schedule.

* `transfer_on_schedule`: the transfer of `Foundations/BackwardDemand` from the local step at the
  demands `horizon D N K (t+1) x`, `t < N` (`scheduleStep`);
* `scheduled_continuation_iteration`: if `actualStageBody` holds at every stage `t < T` at the
  demand `horizon D T K (t+1) x` (`scheduledStageInputs`) and the observation holds at the stage
  zero at the demand `horizon D T K 0 x`, then it holds at the stage `T` at the demand `K`;
* `scheduled_disk_agreement`, `scheduled_pole_contradiction`: the statements of
  `ActualLaplacePole.final_disk_agreement` and `ActualLaplacePole.actual_pole_contradiction` with
  `scheduledStageInputs` in place of `actualStageInputs`.

Not proved here: `scheduledStageInputs` (every conjunct of `actualStageBody`, on the schedule), and
the other hypotheses of `ActualLaplacePole.actual_pole_contradiction`, unchanged: the initial
agreement at the stage zero with the length of its germ; the density inputs, the length, the
canonical coefficients and the cap of the germ at the stage `T`; `5(d+1) ≤ P`; the bound of the
phases and the lower bound `witness` of the pole test.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.ActualScheduleOnSchedule

open_ipra exports
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations
open LeanProofs.IPRA.Foundations.BoundedFormulas (BF)
open LeanProofs.IPRA.Foundations.BackwardDemand
  (horizon subst_horizon observation observationBit subst_observation subst_observationBit bit_of_observation
    observation_of_bit observation_demand_congr horizon_step horizon_final)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalFiniteSum (sum)
open GaussianRationalLowerBounds (lower)
open ActualLaplaceFloor (near_prefix)
open ActualLaplaceIteration (actualStageBody excess stage_body five_payment)
open ActualLaplacePole (base_of_disk)
open ActualLaplaceStep (actual_witness_contradiction)
open FinitePolePilotBox (phaseBody phaseBounds)
open FinitePolePilotChain (diskCap)
open FinitePolePilotDisk (innerAgreement)
open FinitePolePilotIteration (obsCode obs_correct rows_window_congr stageObservation stage_step)
open FinitePolePilotTransfer (coefficientRows disk_of_coefficients)
open PrimeRemainderDyadicLaplaceQuadrature (Grid argumentBody nearRows sourceReady weightBody)
open PrimeRemainderLaplaceCauchyDiskCaps (canonicalCoefficients)
open PrimeRemainderLaplaceCoefficientBuffer (buffer)

variable {n : ℕ} {Γ : List (Fm PTm n)}

@[simp] private theorem subst_one {m : ℕ} (σ : Fin n → PTm m) :
    Syn.subst σ (one : PTm n) = one := by
  simp only [one, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero]

/-! ### The transfer on the schedule -/

/-- The local step at the demands of the backward schedule: at every stage `t < N`, the
observation at the demand `horizon D N K t x = D(t, horizon D N K (t+1) x, x)` gives the
observation of the stage `t+1` at the demand `horizon D N K (t+1) x`. -/
def scheduleStep (A : BF) (D : PR 3) (N K x : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift N) ⟶
    observation A (var 0)
      (ap3 D (var 0) (horizon D (Syn.shift N) (Syn.shift K) (succ (var 0)) (Syn.shift x)) (Syn.shift x))
      (Syn.shift x) ⟶
    observation A (succ (var 0)) (horizon D (Syn.shift N) (Syn.shift K) (succ (var 0)) (Syn.shift x)) (Syn.shift x))

/-- The backward transfer from the local step on the schedule. -/
theorem transfer_on_schedule (A : BF) (D : PR 3) (N K x : PTm n)
    (hbase : Γ ⊢[PRAAx] observation A zero (horizon D N K zero x) x)
    (hstep : Γ ⊢[PRAAx] scheduleStep A D N K x) :
    Γ ⊢[PRAAx] observation A N K x := by
  let P : Fm PTm (n + 1) := observationBit A (var 0)
    (horizon D (Syn.shift N) (Syn.shift K) (var 0) (Syn.shift x)) (Syn.shift x) ≐ one
  have atEnd : Γ ⊢[PRAAx] P.subst (Syn.inst N) := by
    refine qfIndUpTo N trivial ?_ ?_
    · ipra_ind_simp [P, subst_observationBit, subst_horizon, subst_one, Syn.subst_inst_shift]
      exact bit_of_observation A _ _ _ hbase
    · ipra_ind_simp [P, subst_observationBit, subst_horizon, subst_one, subst_repl_shift]
      ipra_enter [range]
      let Δ := lt (var 0) (Syn.shift N) :: P :: Γ.map Fm.shift
      have previous := observation_of_bit A _ _ _ (Prf.hyp1 : Δ ⊢[PRAAx] P)
      have scheduled := observation_demand_congr A _ _ (horizon_step D _ _ _ _ range) previous
      have contract : Δ ⊢[PRAAx] lt (var 0) (Syn.shift N) ⟶
          observation A (var 0)
            (ap3 D (var 0) (horizon D (Syn.shift N) (Syn.shift K) (succ (var 0)) (Syn.shift x)) (Syn.shift x))
            (Syn.shift x) ⟶
          observation A (succ (var 0)) (horizon D (Syn.shift N) (Syn.shift K) (succ (var 0)) (Syn.shift x))
            (Syn.shift x) := hstep.allOpen.wk.wk
      exact bit_of_observation A _ _ _ ((contract.impE range).impE scheduled)
  have terminal : Γ ⊢[PRAAx] observationBit A N (horizon D N K N x) x ≐ one := by
    simpa only [P, Fm.subst_eq, subst_observationBit, subst_horizon, subst_one,
      Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using atEnd
  exact observation_demand_congr A N x (horizon_final D N K x)
    (observation_of_bit A _ _ _ terminal)

/-! ### The iteration on the actual quadrature -/

/-- The stage inputs of the actual quadrature at every stage `t < T`, at the demand
`horizon D T K (t+1) x` of the backward schedule that ends with the demand `K` at the stage `T`. -/
def scheduledStageInputs (g : Grid) (Nw Dg G Bc : PTm 3) (D : PR 3) (T K x : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift T) ⟶
    actualStageBody g Nw Dg G Bc D (var 0)
      (horizon D (Syn.shift T) (Syn.shift K) (succ (var 0)) (Syn.shift x)) (Syn.shift x))

/-- The iteration from the stage inputs on the schedule. -/
theorem scheduled_continuation_iteration (g : Grid) (Nw Dg G Bc : PTm 3) (D : PR 3) (T K x : PTm n)
    (inputs : Γ ⊢[PRAAx] scheduledStageInputs g Nw Dg G Bc D T K x)
    (base : Γ ⊢[PRAAx] stageObservation (weightBody g) (argumentBody g) Nw Dg G zero (horizon D T K zero x) x) :
    Γ ⊢[PRAAx] stageObservation (weightBody g) (argumentBody g) Nw Dg G T K x := by
  let f := weightBody g
  let h := argumentBody g
  let A := obsCode f h Nw Dg G
  have step : Γ ⊢[PRAAx] scheduleStep A D T K x := by
    refine .allI (.impI (.impI ?_))
    let X : PTm (n+1) := Syn.shift x
    let k : PTm (n+1) := horizon D (Syn.shift T) (Syn.shift K) (succ (var 0)) X
    let p : PTm (n+1) := ap3 D (var 0) k X
    let Δ : List (Fm PTm (n+1)) := observation A (var 0) p X :: lt (var 0) (Syn.shift T) :: Γ.map Fm.shift
    have body : Δ ⊢[PRAAx] actualStageBody g Nw Dg G Bc D (var 0) k X := inputs.allOpen.wk.wk.impE Prf.hyp1
    have inp := stage_body g Nw Dg G Bc D (var 0) k X body
    have held : Δ ⊢[PRAAx] observation A (var 0) p X := Prf.hyp0
    have obs := (obs_correct f h Nw Dg G (var 0) p X).iffMp held
    exact (obs_correct f h Nw Dg G (succ (var 0)) k X).iffMpr
      (stage_step f h Nw Dg G Bc (excess Nw D) D (var 0) k X inp obs)
  exact (obs_correct f h Nw Dg G T K x).iffMp
    (transfer_on_schedule A D T K x ((obs_correct f h Nw Dg G _ _ _).iffMpr base) step)

/-! ### The final agreement and the contradiction -/

/-- After `T` stages the window of the stage `T` agrees with its germ within `2^-(P ∸ (d+1))` on
the inner disk. -/
theorem scheduled_disk_agreement (g : Grid) (Nw Dg G Bc : PTm 3) (D : PR 3) (T P x : PTm n)
    (inputs : Γ ⊢[PRAAx] scheduledStageInputs g Nw Dg G Bc D T P x)
    (hC₀ : Γ ⊢[PRAAx] length (inst3 G zero (horizon D T P zero x) x) ≐
      succ (inst3 Dg zero (horizon D T P zero x) x))
    (initial : Γ ⊢[PRAAx] innerAgreement
      (buffer (weightBody g) (argumentBody g) (inst3 Dg zero (horizon D T P zero x) x)
        (inst3 Nw zero (horizon D T P zero x) x) (pairT zero x))
      (inst3 G zero (horizon D T P zero x) x) (horizon D T P zero x))
    (hC : Γ ⊢[PRAAx] length (inst3 G T P x) ≐ succ (inst3 Dg T P x))
    (hdeg : Γ ⊢[PRAAx] le (succ (inst3 Dg T P x)) P) :
    Γ ⊢[PRAAx] innerAgreement
      (buffer (weightBody g) (argumentBody g) (inst3 Dg T P x) (inst3 Nw T P x+zero) (pairT T x))
      (inst3 G T P x) (monus P (succ (inst3 Dg T P x))) := by
  let N := inst3 Nw T P x
  let d := inst3 Dg T P x
  let C := inst3 G T P x
  let y := pairT T x
  have base := base_of_disk g Nw Dg G (horizon D T P zero x) x hC₀ initial
  have obs : Γ ⊢[PRAAx] coefficientRows (weightBody g) (argumentBody g) N d y C P :=
    scheduled_continuation_iteration g Nw Dg G Bc D T P x inputs base
  have obs' : Γ ⊢[PRAAx] coefficientRows (weightBody g) (argumentBody g) (N+zero) d y C P :=
    rows_window_congr (weightBody g) (argumentBody g) d y C P (add_zero N).eqSymm obs
  exact disk_of_coefficients (weightBody g) (argumentBody g) (N+zero) d y C P hC hdeg obs'

/-- The finite pole argument with the stage inputs required on the schedule only. -/
theorem scheduled_pole_contradiction (g : Grid) (phase : PTm 2) (Nw Dg G Bc : PTm 3) (D : PR 3)
    (T P x B : PTm n) (φ : Fm PTm n)
    (inputs : Γ ⊢[PRAAx] scheduledStageInputs g Nw Dg G Bc D T P x)
    (hC₀ : Γ ⊢[PRAAx] length (inst3 G zero (horizon D T P zero x) x) ≐
      succ (inst3 Dg zero (horizon D T P zero x) x))
    (initial : Γ ⊢[PRAAx] innerAgreement
      (buffer (weightBody g) (argumentBody g) (inst3 Dg zero (horizon D T P zero x) x)
        (inst3 Nw zero (horizon D T P zero x) x) (pairT zero x))
      (inst3 G zero (horizon D T P zero x) x) (horizon D T P zero x))
    (hs : Γ ⊢[PRAAx] sourceReady g (pairT T x))
    (hn : Γ ⊢[PRAAx] nearRows g (inst3 Nw T P x) (pairT T x))
    (hC : Γ ⊢[PRAAx] length (inst3 G T P x) ≐ succ (inst3 Dg T P x))
    (hcan : Γ ⊢[PRAAx] canonicalCoefficients (inst3 G T P x) (inst3 Dg T P x) (succ (inst3 Dg T P x)))
    (germ : Γ ⊢[PRAAx] diskCap (inst3 G T P x) (num 4) one B one)
    (hpay : Γ ⊢[PRAAx] le (num 5*succ (inst3 Dg T P x)) P)
    (hc : Γ ⊢[PRAAx] phaseBounds phase (inst3 Nw T P x) (pairT T x))
    (witness : Γ ⊢[PRAAx] lower
      (sum (phaseBody phase (weightBody g) (argumentBody g)) (inst3 Nw T P x)
        (pairT (succ (inst3 Dg T P x)) (pairT T x)))
      (succ (two*(B+one))) one) :
    Γ ⊢[PRAAx] φ := by
  let N := inst3 Nw T P x
  let d := inst3 Dg T P x
  let C := inst3 G T P x
  let y := pairT T x
  have pay := five_payment (succ d) P hpay
  have agreement := scheduled_disk_agreement g Nw Dg G Bc D T P x inputs hC₀ initial hC pay.andE₁
  have near : Γ ⊢[PRAAx] nearRows g (N+zero) y :=
    near_prefix g (N+zero) N y (le_congr (add_zero N).eqSymm (.eqRefl _) (le_refl N)) hn
  exact actual_witness_contradiction g phase N zero d y C B (monus P (succ d)) φ hs near hC hcan germ agreement
    pay.andE₂ hc witness

#print axioms transfer_on_schedule
#print axioms scheduled_continuation_iteration
#print axioms scheduled_pole_contradiction

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.ActualScheduleOnSchedule
