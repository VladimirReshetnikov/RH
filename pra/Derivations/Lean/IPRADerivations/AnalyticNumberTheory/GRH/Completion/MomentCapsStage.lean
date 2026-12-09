import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SlackSchedulePole

/-!
# The moment caps and the recentring inside the step of the iteration

Notation as in `WideCapCoefficients`, `KernelNodesReduction` and `WideCapAssembly`. At a stage `t`
of the concrete schedule with the demand `k` of the stage `t+1` and the datum `x`: `p = D(t,k,x)`,
`N` the window of the stage `t` at the demand `p`, `M ≤ N` the window of the stage `t+1`, `d` and
`d'` the degrees of the stages `t` and `t+1`, `C` the germ of the stage `t`, `B = cap(t,x)` its cap
on the disk `|z| ≤ 32`, `c_j(M,(t,x))` the moments of the window `M` at the datum `(t,x)`.

`KernelNodesReduction.coefficients_of_nodes` needs the moment cap `c_j(M,(t,x)) ≤ 2^L` for `j ≤ d'`
(`momentCaps`). Inside the step of the iteration the observation of the stage `t` (the coefficient
table `|c_j(N,(t,x)) - γ_j| ≤ 8^j/2^p`, `FinitePolePilotIteration.stageObservation`) is available,
and with it `WideCapCoefficients.high_caps` gives `c_j(M,(t,x)) ≤ (B+1)/2^j` for `j ≤ d`. Proved
here, as object derivations for free terms:

* `caps_of_high`: `momentCaps … L` from the table `c_j(M) ≤ (B+1)/2^j` for `j ≤ d`, `d' ≤ d` and the
  room `B+1 ≤ 2^L`;
* `stage_moment_caps`: on the concrete schedule, `momentCaps` of the window `M` of the stage `t+1`
  at the datum `(t,x)` from the density inputs and the wide germ inputs of the stage `t`, the
  observation of the stage `t` at its demand, and the room `cap(t,x)+1 ≤ 2^L` (the order relations
  `d' ≤ d` and `4d ≤ p` hold on the schedule: `ChartRecentringAssembly.degree_order`,
  `WideCapOverlap.schedule_orders`);
* `stage_recentring`: `WideCapOverlap.chartRecentring` at the stage `t` from the same data, the
  agreement of the Taylor arguments, and the per-node kernel recentring
  `KernelNodesReduction.nodeKernelRecentring` at the precision `(k+3) + (d'+1) + L`; it is the chain
  `coefficients_of_nodes`, `ChartRecentringCoefficients.kernel_of_coefficients`,
  `ChartRecentringHead.recentring_of_kernel` with the moment caps of `stage_moment_caps`;
* `observed_wide_pole_contradiction`: `WideCapAssembly.wide_pole_contradiction` with the recentring
  of every stage required only under the observation of that stage
  (`stageObservation … t (D(t,k_t,x)) x ⟶ chartRecentring …`). The proof feeds the observation that
  `WideCapAssembly.observedStageInputs` provides to the recentring before `wide_stage_body`.

Not proved here: the displayed hypotheses of each theorem. For `stage_recentring` these are the
density inputs and the wide germ inputs of the stage `t`, the room `cap(t,x)+1 ≤ 2^L`, the
observation of the stage `t`, `argumentsAgree` and `nodeKernelRecentring` at the precision
`(k+3)+(d'+1)+L`; for `observed_wide_pole_contradiction` the hypotheses of `wide_pole_contradiction`
with `recentring` weakened to its conditional form.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.MomentCapsStage

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.BackwardDemand (horizon)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianCoefficientNameBounds (unit unit_positive subst_unit bounded_radius_mono)
open GaussianRationalMetric (bounded)
open GaussianRationalFiniteSum (sum)
open GaussianRationalFubini (column)
open GaussianRationalLowerBounds (lower)
open PrimeRemainderPositiveLaplaceMoments (matrix)
open PrimeRemainderLaplaceCoefficientBuffer (buffer)
open PrimeRemainderDyadicLaplaceQuadrature (Grid argumentBody nearRows sourceReady weightBody positive_grid)
open PrimeRemainderLaplaceCauchyDiskCaps (canonicalCoefficients)
open ActualScheduleAssembly (densityInputs onSchedule)
open ActualScheduleClock (capProgram demand degreeProgram tail final_payment)
open ActualScheduleWindow (windowProgram gridGuards window_guard)
open FinitePolePilotBox (phaseBody phaseBounds)
open FinitePolePilotChain (diskCap)
open FinitePolePilotDisk (innerAgreement)
open FinitePolePilotIteration (stageObservation)
open FinitePolePilotTail (positive_terms_mono)
open WideCapCoefficients (columnCaps subst_columnCaps high_caps disk_circle)
open WideCapOverlap (truncationGuard chartRecentring schedule_orders)
open WideCapAssembly (observedStageInputs observed_pole_contradiction wideGermInputs wide_stage_body)
open ChartRecentringHead (recentring_of_kernel)
open ChartRecentringAssembly (degree_order)
open ChartRecentringCoefficients (kernel_of_coefficients)
open KernelNodesReduction (nodeKernelRecentring argumentsAgree momentCaps coefficients_of_nodes)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### The moment caps from the high caps -/

/-- `c_j(M) ≤ 2^L` for one `j ≤ d'` from `c_j(M) ≤ (B+1)/2^j` (`j ≤ d`), `d' ≤ d`, `B+1 ≤ 2^L`. -/
theorem cap_of_high (weight argument : PTm 2) (M d d' y B L j : PTm n)
    (high : Γ ⊢[PRAAx] columnCaps weight argument M (succ d) y (B+one) one)
    (hdd : Γ ⊢[PRAAx] le d' d) (room : Γ ⊢[PRAAx] le (succ B) (unit L)) (hj : Γ ⊢[PRAAx] lt j (succ d')) :
    Γ ⊢[PRAAx] bounded (column (matrix weight argument) j M y) (unit L) one := by
  have c := WideCapCoefficients.caps_at weight argument M (succ d) y (B+one) one j high
    (lt_of_lt_of_le hj (Common.succ_le_succ hdd))
  have rad : Γ ⊢[PRAAx] le ((B+one)*one) (unit L*unit (one*j)) :=
    le_trans (le_congr (by ipra_ring : Γ ⊢[PRAAx] succ B ≐ (B+one)*one) (Common.mul_one_right' (unit L)) room)
      (mul_le_mul_left (unit L) (unit_positive (one*j)))
  exact bounded_radius_mono _ _ _ _ _ (unit_positive _) (le_refl one) rad c

/-- `momentCaps … L` from the table `c_j(M) ≤ (B+1)/2^j` for `j ≤ d`, `d' ≤ d` and `B+1 ≤ 2^L`. -/
theorem caps_of_high (weight argument : PTm 2) (M d d' y B L : PTm n)
    (high : Γ ⊢[PRAAx] columnCaps weight argument M (succ d) y (B+one) one)
    (hdd : Γ ⊢[PRAAx] le d' d) (room : Γ ⊢[PRAAx] le (succ B) (unit L)) :
    Γ ⊢[PRAAx] momentCaps weight argument M d' y L := by
  unfold momentCaps
  ipra_enter [hj] with [high,hdd,room] using [subst_columnCaps,subst_unit]
  exact cap_of_high weight argument _ _ _ _ _ _ (var 0) high hdd room hj

/-! ### One stage of the concrete schedule -/

/-- The moment caps of the window of the stage `t+1` at the datum `(t,x)`, from the density and the
wide germ inputs of the stage `t`, its observation, and the room `cap(t,x)+1 ≤ 2^L`. -/
theorem stage_moment_caps (g : Grid) (cap : PTm 2) (extra G : PTm 3) (t k x L : PTm n)
    (density : Γ ⊢[PRAAx] densityInputs g (windowProgram g cap) (demand cap extra) t k x)
    (germs : Γ ⊢[PRAAx] wideGermInputs G cap (demand cap extra) t k x)
    (room : Γ ⊢[PRAAx] le (succ (inst2 cap t x)) (unit L))
    (obs : Γ ⊢[PRAAx] stageObservation (weightBody g) (argumentBody g) (windowProgram g cap) degreeProgram G t
      (ap3 (demand cap extra) t k x) x) :
    Γ ⊢[PRAAx] momentCaps (weightBody g) (argumentBody g) (inst3 (windowProgram g cap) (succ t) k x)
      (inst3 degreeProgram (succ t) k x) (pairT t x) L := by
  have positive := positive_grid g _ (pairT t x) density.andE₁ density.andE₂
  have orders := schedule_orders (Γ := Γ) cap extra t k x
  have high := high_caps (weightBody g) (argumentBody g) (inst3 (windowProgram g cap) (succ t) k x) _ _ (pairT t x) _
    (inst2 cap t x) _ (window_guard g cap extra t k x) positive.andE₁ positive.andE₂ germs.andE₁ germs.andE₂.andE₁
    (disk_circle _ _ _ germs.andE₂.andE₂.andE₁) obs orders.andE₂.andE₂.andE₁
  exact caps_of_high _ _ _ _ _ _ _ _ high (degree_order cap extra t k x) room

/-- The recentring of the stage `t` from the density and the wide germ inputs of the stage `t`, the
room `cap(t,x)+1 ≤ 2^L`, the observation of the stage `t`, the agreement of the Taylor arguments and
the per-node kernel recentring at the precision `(k+3)+(d'+1)+L`. -/
theorem stage_recentring (g : Grid) (cap : PTm 2) (extra G : PTm 3) (t k x L : PTm n)
    (density : Γ ⊢[PRAAx] densityInputs g (windowProgram g cap) (demand cap extra) t k x)
    (germs : Γ ⊢[PRAAx] wideGermInputs G cap (demand cap extra) t k x)
    (room : Γ ⊢[PRAAx] le (succ (inst2 cap t x)) (unit L))
    (obs : Γ ⊢[PRAAx] stageObservation (weightBody g) (argumentBody g) (windowProgram g cap) degreeProgram G t
      (ap3 (demand cap extra) t k x) x)
    (agree : Γ ⊢[PRAAx] argumentsAgree (argumentBody g) (inst3 (windowProgram g cap) (succ t) k x)
      (pairT t x) (pairT (succ t) x))
    (nodes : Γ ⊢[PRAAx] nodeKernelRecentring (weightBody g) (argumentBody g) (inst3 (windowProgram g cap) (succ t) k x)
      (inst3 degreeProgram t (ap3 (demand cap extra) t k x) x) (inst3 degreeProgram (succ t) k x)
      (pairT t x) (pairT (succ t) x) (succ (k+two)+succ (inst3 degreeProgram (succ t) k x)+L)) :
    Γ ⊢[PRAAx] chartRecentring (weightBody g) (argumentBody g) (inst3 (windowProgram g cap) (succ t) k x)
      (inst3 degreeProgram t (ap3 (demand cap extra) t k x) x) (inst3 degreeProgram (succ t) k x)
      (pairT t x) (pairT (succ t) x) k := by
  have pos := positive_grid g _ _ density.andE₁ density.andE₂
  have hMN := window_guard (Γ := Γ) g cap extra t k x
  exact recentring_of_kernel _ _ _ _ _ _ _ _ (degree_order cap extra t k x)
    (kernel_of_coefficients _ _ _ _ _ _ _ _
      (coefficients_of_nodes _ _ _ _ _ _ _ _ L (positive_terms_mono _ _ _ _ hMN pos.andE₁)
        (positive_terms_mono _ _ _ _ hMN pos.andE₂) agree
        (stage_moment_caps g cap extra G t k x L density germs room obs) nodes))

/-! ### The iteration with the recentring under the observation of its stage -/

/-- `WideCapAssembly.wide_pole_contradiction` with the recentring of every stage `t < T` required
only under the observation of the stage `t` at its demand. -/
theorem observed_wide_pole_contradiction (g : Grid) (phase cap : PTm 2) (extra G : PTm 3)
    (T P x B : PTm n) (φ : Fm PTm n)
    (density : Γ ⊢[PRAAx] onSchedule T
      (densityInputs g (windowProgram g cap) (demand cap extra) (var 0)
        (horizon (demand cap extra) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x)))
    (germs : Γ ⊢[PRAAx] onSchedule T
      (wideGermInputs G cap (demand cap extra) (var 0)
        (horizon (demand cap extra) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x)))
    (guards : Γ ⊢[PRAAx] onSchedule T
      (gridGuards g
        (num 32*tail cap (var 0)
          (horizon (demand cap extra) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x))
        (var 0) (Syn.shift x)))
    (truncation : Γ ⊢[PRAAx] onSchedule T
      (truncationGuard
        (inst3 degreeProgram (var 0) (ap3 (demand cap extra) (var 0)
          (horizon (demand cap extra) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x))
          (Syn.shift x))
        (inst3 degreeProgram (succ (var 0))
          (horizon (demand cap extra) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x))
        (inst2 cap (var 0) (Syn.shift x))
        (horizon (demand cap extra) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x))))
    (recentring : Γ ⊢[PRAAx] onSchedule T
      (stageObservation (weightBody g) (argumentBody g) (windowProgram g cap) degreeProgram G (var 0)
          (ap3 (demand cap extra) (var 0)
            (horizon (demand cap extra) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x))
          (Syn.shift x) ⟶
        chartRecentring (weightBody g) (argumentBody g)
          (inst3 (windowProgram g cap) (succ (var 0))
            (horizon (demand cap extra) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x))
          (inst3 degreeProgram (var 0) (ap3 (demand cap extra) (var 0)
            (horizon (demand cap extra) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x))
            (Syn.shift x))
          (inst3 degreeProgram (succ (var 0))
            (horizon (demand cap extra) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x))
          (pairT (var 0) (Syn.shift x)) (pairT (succ (var 0)) (Syn.shift x))
          (horizon (demand cap extra) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x))))
    (hC₀ : Γ ⊢[PRAAx] length (inst3 G zero (horizon (demand cap extra) T P zero x) x) ≐
      succ (inst3 degreeProgram zero (horizon (demand cap extra) T P zero x) x))
    (initial : Γ ⊢[PRAAx] innerAgreement
      (buffer (weightBody g) (argumentBody g) (inst3 degreeProgram zero (horizon (demand cap extra) T P zero x) x)
        (inst3 (windowProgram g cap) zero (horizon (demand cap extra) T P zero x) x) (pairT zero x))
      (inst3 G zero (horizon (demand cap extra) T P zero x) x) (horizon (demand cap extra) T P zero x))
    (hs : Γ ⊢[PRAAx] sourceReady g (pairT T x))
    (hn : Γ ⊢[PRAAx] nearRows g (inst3 (windowProgram g cap) T P x) (pairT T x))
    (hC : Γ ⊢[PRAAx] length (inst3 G T P x) ≐ succ (inst3 degreeProgram T P x))
    (hcan : Γ ⊢[PRAAx] canonicalCoefficients (inst3 G T P x) (inst3 degreeProgram T P x)
      (succ (inst3 degreeProgram T P x)))
    (germ : Γ ⊢[PRAAx] diskCap (inst3 G T P x) (num 4) one B one)
    (hP : Γ ⊢[PRAAx] le (num 5) P)
    (hc : Γ ⊢[PRAAx] phaseBounds phase (inst3 (windowProgram g cap) T P x) (pairT T x))
    (witness : Γ ⊢[PRAAx] lower
      (sum (phaseBody phase (weightBody g) (argumentBody g)) (inst3 (windowProgram g cap) T P x)
        (pairT (succ (inst3 degreeProgram T P x)) (pairT T x)))
      (succ (two*(B+one))) one) :
    Γ ⊢[PRAAx] φ := by
  have inputs : Γ ⊢[PRAAx] observedStageInputs g (windowProgram g cap) degreeProgram G (capProgram cap)
      (demand cap extra) T P x := by
    refine .allI (.impI (.impI ?_))
    exact wide_stage_body g cap extra G (var 0) _ _
      (density.allOpen.wk.wk.impE Prf.hyp1) (germs.allOpen.wk.wk.impE Prf.hyp1)
      (guards.allOpen.wk.wk.impE Prf.hyp1) (truncation.allOpen.wk.wk.impE Prf.hyp1)
      ((recentring.allOpen.wk.wk.impE Prf.hyp1).impE Prf.hyp0) Prf.hyp0
  exact observed_pole_contradiction g phase (windowProgram g cap) degreeProgram G (capProgram cap) (demand cap extra)
    T P x B φ inputs hC₀ initial hs hn hC hcan germ (final_payment T P x hP) hc witness

#print axioms caps_of_high
#print axioms stage_moment_caps
#print axioms stage_recentring
#print axioms observed_wide_pole_contradiction

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.MomentCapsStage
