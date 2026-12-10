import IPRADerivations.AnalyticNumberTheory.GRH.Completion.ScheduleGuardsAnchor
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.ScheduleGuardsSides
import IPRADerivations.Foundations.PowerTactics

/-!
# The stage inputs of the anchored pole-sum continuation from the separations and one bound on `P`

`AnchorMixedSchedule.scheduledPathInputs` asks, at every stage `0 < t < T` and for the horizon
demand `k = H(t+1)` of the backward schedule, for `PoleSumFactor.polarSide`,
`AnchorMixedSchedule.anchorGuards` and `PoleSumFactor.productSide`. For the cap program
`constantCap c` and the demand program `D = demand (constantCap c) extra` (the continuation has
`extra = contSlack g c`), all of their clauses except the separations of the centres are order
relations between terms of the schedule, and they follow from lower bounds of the final precision
`P` (`ScheduleGuardsAnchor`, `ScheduleGuardsSides`, with `P ≤ H(t+1)`:
`ScheduleGuardsHorizon.final_le_horizon`).

* `separationPath rb r0 Ru Rt ctr e F T x`: the separations (`PoleSumChart.polarApart`) of the
  centres `ctr(t,x)` and `ctr(t+1,x)` from the poles, at every stage `0 < t < T`;
* `scheduled_path_of_schedule`: **`scheduledPathInputs` from `separationPath`**, the global
  hypotheses `1 ≤ e`, `64 ≤ J`, `C ≤ Ag`, `(Uk/Vk)·64 ≤ R`, `2(Ag+Ah) ≤ 2^b`, `Ag·Ah+1 ≤ c(x)`, the
  bound `⌈log₂ Λ⌉ + H(1) + b + 5 ≤ pk(x)`, and one threshold `n0` with

      `2Λ·2^(b+9) ≤ 2^n0`,  `16·R ≤ n0`,  `Ag·2^(b+8) ≤ 2^n0`,  `2·256·Ag·Ah ≤ 2^n0`,  `1 ≤ n0`,
      `10·n0 ≤ P`;

* `pathFloor R Λ b Ag Ah = ⌈log₂(2Λ·2^(b+9))⌉ + 16R + ⌈log₂(Ag·2^(b+8))⌉ + ⌈log₂(512·Ag·Ah)⌉ + 1`
  and `scheduled_path_of_floor`: the same with the thresholds replaced by the ONE inequality
  **`10·pathFloor R Λ b Ag Ah ≤ P`**.

Not proved here: `separationPath` (reduced to gaps at the last centre in `BoxRightmost*`); the
global hypotheses listed above; the bound on `pk(x)`; the bound on `P`. They are named arguments.
-/

set_option autoImplicit false
set_option maxHeartbeats 3200000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.ScheduleGuardsPath

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.BackwardDemand (horizon horizon_step subst_horizon)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GaussianCoefficientNameBounds (unit)
open GaussianRootSchedule (binaryLength binary_length_correct subst_binaryLength)
open ActualScheduleClock (demand degreeProgram)
open ChartRecentringGuard (constantCap capAt constant_cap_at subst_capAt)
open PoleSumChart (polarApart polarCap)
open PoleSumFactor (polarSide productSide)
open AnchorMixedSchedule (anchorGuards scheduledPathInputs)
open ScheduleGuardsHorizon (final_le_horizon horizon_antitone)
open ScheduleGuardsFactorial (one_le_two)
open ScheduleGuardsAnchor (anchor_guards_at_stage)
open ScheduleGuardsSides (polar_side_at_stage product_side_at_stage)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The separations of the centres `ctr(t,x)`, `ctr(t+1,x)` from the poles at every stage
`0 < t < T`. -/
def separationPath (rb r0 Ru Rt : PTm 1) (ctr : PTm 2) (e F T x : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift T) ⟶ lt zero (var 0) ⟶
    (polarApart (inst1 rb (Syn.shift x)) (inst1 r0 (Syn.shift x)) (inst1 Ru (Syn.shift x))
        (inst1 Rt (Syn.shift x)) (inst2 ctr (var 0) (Syn.shift x)) (Syn.shift e) (Syn.shift F) ⋏
      polarApart (inst1 rb (Syn.shift x)) (inst1 r0 (Syn.shift x)) (inst1 Ru (Syn.shift x))
        (inst1 Rt (Syn.shift x)) (inst2 ctr (succ (var 0)) (Syn.shift x)) (Syn.shift e) (Syn.shift F)))

private theorem five_le_ten (m k : PTm n) (h : Γ ⊢[PRAAx] le (num 10*m) k) :
    Γ ⊢[PRAAx] le (num 5*m) k := by ipra_le! with [h]

/-- **The stage inputs of the anchored pole-sum model from the separations and lower bounds of the
final precision.** -/
theorem scheduled_path_of_schedule (rb r0 Ru Rt Rk pk c : PTm 1) (ctr : PTm 2) (extra : PTm 3)
    (e F M J Ag Ah Uk Vk Λ b n0 T P x : PTm n)
    (seps : Γ ⊢[PRAAx] separationPath rb r0 Ru Rt ctr e F T x)
    (he : Γ ⊢[PRAAx] le one e) (hJ : Γ ⊢[PRAAx] le (num 64) J)
    (hAg : Γ ⊢[PRAAx] le (polarCap (inst1 Ru x) (inst1 Rt x) F M) Ag)
    (reachκ : Γ ⊢[PRAAx] le (Uk*num 64) (inst1 Rk x*(Vk*one)))
    (hb : Γ ⊢[PRAAx] le (two*(Ag+Ah)) (pw two b))
    (hcap : Γ ⊢[PRAAx] le (Ag*Ah+one) (capAt c x))
    (hCa : Γ ⊢[PRAAx] le (two*(Λ*pw two (b+num 9))) (pw two n0))
    (hR : Γ ⊢[PRAAx] le (num 16*inst1 Rk x) n0)
    (hCp : Γ ⊢[PRAAx] le (Ag*pw two (b+num 8)) (pw two n0))
    (hCq : Γ ⊢[PRAAx] le (two*(num 256*(Ag*Ah))) (pw two n0))
    (hn0 : Γ ⊢[PRAAx] le one n0)
    (hP : Γ ⊢[PRAAx] le (num 10*n0) P)
    (hq : Γ ⊢[PRAAx] le
      (binaryLength Λ+(horizon (demand (constantCap c) extra) T P (succ zero) x+(b+num 5)))
      (inst1 pk x)) :
    Γ ⊢[PRAAx] scheduledPathInputs rb r0 Ru Rt Rk pk ctr (constantCap c)
      (demand (constantCap c) extra) e F M J Ag Ah Uk Vk Λ b T P x := by
  unfold polarCap at hAg
  unfold scheduledPathInputs
  ipra_enter [hlt, hpos] with [he, hJ, hAg, reachκ, hb, hcap, hCa, hR, hCp, hCq, hn0, hP, hq] using
    [subst_inst1, PTm.subst_num, subst_binaryLength, subst_horizon, subst_capAt, subst_length]
  have body := (seps.allOpen.wk.wk.impE hlt).impE hpos
  have hk10 := le_trans hP
    (final_le_horizon (constantCap c) extra (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x))
  have hk5 := five_le_ten _ _ hk10
  have hpH := le_congr
    (horizon_step (demand (constantCap c) extra) (Syn.shift T) (Syn.shift P) (var 0) (Syn.shift x) hlt)
    (.eqRefl _)
    (horizon_antitone (constantCap c) extra (Syn.shift T) (Syn.shift P) (Syn.shift x) (succ zero)
      (var 0) hpos)
  exact .andI
    (polar_side_at_stage rb r0 Ru Rt ctr (constantCap c) extra _ _ (Syn.shift M) _ _ _ _ (var 0) _
      (Syn.shift x) body.andE₁ body.andE₂ hAg he hJ hCp hn0 hk5)
    (.andI
      (anchor_guards_at_stage Rk pk (constantCap c) extra _ _ _ _ _ _ (var 0) _ (Syn.shift x) reachκ hCa
        hR hn0 hk5
        (horizon_antitone (constantCap c) extra (Syn.shift T) (Syn.shift P) (Syn.shift x) (succ zero)
          (succ (var 0)) (Common.one_le_succ (var 0))) hpH hq)
      (product_side_at_stage (constantCap c) (constantCap c) extra _ _ _ _ (var 0) _ (Syn.shift x) hb
        (by rw [constant_cap_at]; exact hcap) hCq hn0 hk10))

/-! ### An explicit threshold -/

/-- `⌈log₂(2Λ·2^(b+9))⌉ + 16·R + ⌈log₂(Ag·2^(b+8))⌉ + ⌈log₂(512·Ag·Ah)⌉ + 1`: a demand threshold for
all the order clauses of the stage inputs. -/
def pathFloor (R Λ b Ag Ah : PTm n) : PTm n :=
  binaryLength (two*(Λ*pw two (b+num 9)))+num 16*R+binaryLength (Ag*pw two (b+num 8))+
    binaryLength (two*(num 256*(Ag*Ah)))+one
ipra_subst pathFloor [subst_binaryLength]

/-- **The stage inputs of the anchored pole-sum model from the separations and the ONE inequality
`10·pathFloor R Λ b Ag Ah ≤ P`** (with the global hypotheses and the bound on `pk(x)`). -/
theorem scheduled_path_of_floor (rb r0 Ru Rt Rk pk c : PTm 1) (ctr : PTm 2) (extra : PTm 3)
    (e F M J Ag Ah Uk Vk Λ b T P x : PTm n)
    (seps : Γ ⊢[PRAAx] separationPath rb r0 Ru Rt ctr e F T x)
    (he : Γ ⊢[PRAAx] le one e) (hJ : Γ ⊢[PRAAx] le (num 64) J)
    (hAg : Γ ⊢[PRAAx] le (polarCap (inst1 Ru x) (inst1 Rt x) F M) Ag)
    (reachκ : Γ ⊢[PRAAx] le (Uk*num 64) (inst1 Rk x*(Vk*one)))
    (hb : Γ ⊢[PRAAx] le (two*(Ag+Ah)) (pw two b))
    (hcap : Γ ⊢[PRAAx] le (Ag*Ah+one) (capAt c x))
    (hP : Γ ⊢[PRAAx] le (num 10*pathFloor (inst1 Rk x) Λ b Ag Ah) P)
    (hq : Γ ⊢[PRAAx] le
      (binaryLength Λ+(horizon (demand (constantCap c) extra) T P (succ zero) x+(b+num 5)))
      (inst1 pk x)) :
    Γ ⊢[PRAAx] scheduledPathInputs rb r0 Ru Rt Rk pk ctr (constantCap c)
      (demand (constantCap c) extra) e F M J Ag Ah Uk Vk Λ b T P x := by
  have h1 : Γ ⊢[PRAAx] le (binaryLength (two*(Λ*pw two (b+num 9))))
      (pathFloor (inst1 Rk x) Λ b Ag Ah) := by unfold pathFloor; ipra_le!
  have h2 : Γ ⊢[PRAAx] le (num 16*inst1 Rk x) (pathFloor (inst1 Rk x) Λ b Ag Ah) := by
    unfold pathFloor; ipra_le!
  have h3 : Γ ⊢[PRAAx] le (binaryLength (Ag*pw two (b+num 8)))
      (pathFloor (inst1 Rk x) Λ b Ag Ah) := by unfold pathFloor; ipra_le!
  have h4 : Γ ⊢[PRAAx] le (binaryLength (two*(num 256*(Ag*Ah))))
      (pathFloor (inst1 Rk x) Λ b Ag Ah) := by unfold pathFloor; ipra_le!
  have h5 : Γ ⊢[PRAAx] le one (pathFloor (inst1 Rk x) Λ b Ag Ah) := by unfold pathFloor; ipra_le!
  exact scheduled_path_of_schedule rb r0 Ru Rt Rk pk c ctr extra e F M J Ag Ah Uk Vk Λ b
    (pathFloor (inst1 Rk x) Λ b Ag Ah) T P x seps he hJ hAg reachκ hb hcap
    (le_trans (binary_length_correct _).andE₁ (pw_le_pw_exp one_le_two h1)) h2
    (le_trans (binary_length_correct _).andE₁ (pw_le_pw_exp one_le_two h3))
    (le_trans (binary_length_correct _).andE₁ (pw_le_pw_exp one_le_two h4)) h5 hP hq

#print axioms scheduled_path_of_schedule
#print axioms scheduled_path_of_floor

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.ScheduleGuardsPath
