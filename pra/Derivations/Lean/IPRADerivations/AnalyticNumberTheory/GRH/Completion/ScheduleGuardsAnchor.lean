import IPRADerivations.AnalyticNumberTheory.GRH.Completion.AnchorMixedSchedule
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.ScheduleGuardsHorizon
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.ScheduleGuardsFactorial
import IPRADerivations.Foundations.PowerTactics

/-!
# The anchor guards of the anchored pole-sum continuation from the schedule

`AnchorMixedSchedule.anchorGuards Rk pk D Uk Vk Λ b t k x` asks, at a stage `t` and for the demand
`k` of the stage `t+1`, with `p = D(t,k,x)`, `d' = deg(k)`, `d = deg(p)` (`deg(p) = ⌊p/5⌋ ∸ 1`),
`e = k+3+b`, `R = Rk(x)`, `q = pk(x)`, `K = anchorDegree R q`:

  `d' ≤ K`,   `d ≤ K`,   `2·Uk ≤ 8Vk·(d'+2)`,   `2·10Uk ≤ 16Vk·(d+2)`,
  `2·Uk^(d'+1)·Λ·2^(e+2) ≤ (8Vk)^(d'+1)·(d'+1)!`,
  `2·(10Uk)^(d+1)·Λ·2^(e+2) ≤ (16Vk)^(d+1)·(d+1)!`,   `Λ·2^(e+2) ≤ 2^q`.

Here they are derived for the demand program `D = demand cap extra` of `ActualScheduleClock` (any cap
and slack program), from `(Uk/Vk)·64 ≤ R` (the hypothesis `reachκ` of the endpoint) and explicit
lower bounds of the demand and of `q`. With `m = d'+1 = ⌊k/5⌋` and `M = d+1 = 2·(4τ+k+extra) ≥ 2k`:
`(Uk/Vk) ≤ R/64`, `2^(e+2) = 2^(k+b+5) ≤ 32^m·2^(b+9)` and `≤ 2^M·2^(b+5)`, so the two factorial
guards follow from `(2Λ·2^(b+9))·R^m ≤ m!`, which holds for `m ≥ n0` if `2Λ·2^(b+9) ≤ 2^n0` and
`16·R ≤ n0` (`ScheduleGuardsFactorial.geometric_le_factorial`).

* `anchor_guards_at_stage`: `anchorGuards` at one stage, from `reachκ`, a threshold `n0` with
  `2Λ·2^(b+9) ≤ 2^n0`, `16·R ≤ n0`, `1 ≤ n0`, `5·n0 ≤ k`, a bound `H` of the two demands
  (`k ≤ H`, `D(t,k,x) ≤ H`) and `⌈log₂ Λ⌉ + H + b + 5 ≤ q`;
* `anchor_guards_of_schedule`: **`anchorGuardPath` (the guards at every stage `0 < t < T` of the
  backward schedule)** from `reachκ`, the threshold `n0`, **`5·n0 ≤ P`** and
  `⌈log₂ Λ⌉ + H₁ + b + 5 ≤ q`, `H₁` the horizon demand of the stage one;
* `anchorFloor R Λ b = ⌈log₂(2Λ·2^(b+9))⌉ + 16·R + 1`, an explicit threshold, and
  `anchor_guards_of_floor`: `anchorGuardPath` from `reachκ`, `5·anchorFloor R Λ b ≤ P` and the bound
  on `q`.

Not proved here: `reachκ` (`(Uk/Vk)·64 ≤ R`), the lower bound `5·n0 ≤ P` of the final precision and
the lower bound `⌈log₂ Λ⌉ + H₁ + b + 5 ≤ pk(x)` of the precision of the change of centre are
hypotheses (named arguments). The second is a condition on the program `pk`: `H₁` is the largest
demand of a positive stage (`NodeJoinTop.nodeStageOne`), a term of `T`, `P`, the cap and the datum.
-/

set_option autoImplicit false
set_option maxHeartbeats 3200000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.ScheduleGuardsAnchor

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.Foundations.BackwardDemand (horizon horizon_step subst_horizon)
open GaussianCoefficientNameBounds (unit)
open GaussianRootSchedule (binaryLength binary_length_correct subst_binaryLength)
open ActualScheduleClock (demand degreeProgram)
open AnchorGermOverlap (anchorDegree)
open AnchorMixedSchedule (anchorGuards anchorGuardPath)
open ScheduleGuardsHorizon (final_le_horizon horizon_antitone degree_lower degree_upper degree_floor
  degree_demand_lower degree_demand_upper)
open ScheduleGuardsFactorial (one_le_two dyadic_low dyadic_high geometric_le_factorial
  anchor_factorial_guard ratio_guard_low ratio_guard_high)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- `q ≤ anchorDegree R q`. -/
theorem precision_le_degree (R q : PTm n) : Γ ⊢[PRAAx] le q (anchorDegree R q) := by
  unfold anchorDegree GaussianScalarExponentialProductTail.rectangleCutoff
    GaussianScalarExponentialProductTail.reserve
  ipra_le!

/-! ### One stage -/

/-- **The anchor guards at one stage**, from lower bounds of the demand and of the precision. -/
theorem anchor_guards_at_stage (Rk pk : PTm 1) (cap : PTm 2) (extra : PTm 3)
    (Uk Vk Λ b n0 H t k x : PTm n)
    (reachκ : Γ ⊢[PRAAx] le (Uk*num 64) (inst1 Rk x*(Vk*one)))
    (hC : Γ ⊢[PRAAx] le (two*(Λ*pw two (b+num 9))) (pw two n0))
    (hR : Γ ⊢[PRAAx] le (num 16*inst1 Rk x) n0)
    (hn0 : Γ ⊢[PRAAx] le one n0)
    (hk : Γ ⊢[PRAAx] le (num 5*n0) k)
    (hkH : Γ ⊢[PRAAx] le k H)
    (hpH : Γ ⊢[PRAAx] le (ap3 (demand cap extra) t k x) H)
    (hq : Γ ⊢[PRAAx] le (binaryLength Λ+(H+(b+num 5))) (inst1 pk x)) :
    Γ ⊢[PRAAx] anchorGuards Rk pk (demand cap extra) Uk Vk Λ b t k x := by
  have hk5 : Γ ⊢[PRAAx] le (num 5) k := by ipra_le! with [hk, hn0]
  -- the low degree `m = d'+1`
  have hm0 : Γ ⊢[PRAAx] le n0 (succ (inst3 degreeProgram (succ t) k x)) :=
    degree_floor (succ t) k x n0 hk5 hk
  have hku := degree_upper (Γ := Γ) (succ t) k x hk5
  have hml := degree_lower (Γ := Γ) (succ t) k x hk5
  -- the high degree `M = d+1`
  have hM := degree_demand_lower (Γ := Γ) cap extra t k x
  have hMp := degree_demand_upper (Γ := Γ) cap extra t k x
  have hn0M : Γ ⊢[PRAAx] le n0 (succ (inst3 degreeProgram t (ap3 (demand cap extra) t k x) x)) := by
    ipra_le! with [hM, hk]
  -- the common degree
  have hqK := precision_le_degree (Γ := Γ) (inst1 Rk x) (inst1 pk x)
  have hHq : Γ ⊢[PRAAx] le H (inst1 pk x) := by ipra_le! with [hq]
  have g1 : Γ ⊢[PRAAx] le (inst3 degreeProgram (succ t) k x)
      (anchorDegree (inst1 Rk x) (inst1 pk x)) := by
    ipra_le! with [hml, hkH, hHq, hqK]
  have g2 : Γ ⊢[PRAAx] le (inst3 degreeProgram t (ap3 (demand cap extra) t k x) x)
      (anchorDegree (inst1 Rk x) (inst1 pk x)) := by
    ipra_le! with [hMp, hpH, hHq, hqK]
  -- the ratio guards
  have g3 := ratio_guard_low Uk Vk (inst1 Rk x) (succ (inst3 degreeProgram (succ t) k x)) reachκ
    (le_trans hR hm0)
  have g4 := ratio_guard_high Uk Vk (inst1 Rk x)
    (succ (inst3 degreeProgram t (ap3 (demand cap extra) t k x) x)) reachκ (le_trans hR hn0M)
  -- the factorial guards
  have g5 : Γ ⊢[PRAAx] le
      (two*pw (Uk*one) (succ (inst3 degreeProgram (succ t) k x))*
        (Λ*pw two (succ (succ (succ (k+two)+b)))))
      (pw (Vk*num 8) (succ (inst3 degreeProgram (succ t) k x))*
        fact (succ (inst3 degreeProgram (succ t) k x))) :=
    anchor_factorial_guard Uk Vk (inst1 Rk x) Λ one (num 8) (num 32) _ (pw two (b+num 9)) _ reachκ
      (by ipra_le!)
      (dyadic_low _ _ (b+num 9) (by ipra_le! with [hku]))
      (geometric_le_factorial _ (inst1 Rk x) _ (le_trans hC (pw_le_pw_exp one_le_two hm0))
        (le_trans hR hm0))
  have hC' : Γ ⊢[PRAAx] le (two*(Λ*pw two (b+num 5)))
      (pw two (succ (inst3 degreeProgram t (ap3 (demand cap extra) t k x) x))) :=
    le_trans (mul_le_mul_left two (mul_le_mul_left Λ
        (pw_le_pw_exp one_le_two (by ipra_le! : Γ ⊢[PRAAx] le (b+num 5) (b+num 9)))))
      (le_trans hC (pw_le_pw_exp one_le_two hn0M))
  have g6 : Γ ⊢[PRAAx] le
      (two*pw (Uk*num 10) (succ (inst3 degreeProgram t (ap3 (demand cap extra) t k x) x))*
        (Λ*pw two (succ (succ (succ (k+two)+b)))))
      (pw (Vk*num 16) (succ (inst3 degreeProgram t (ap3 (demand cap extra) t k x) x))*
        fact (succ (inst3 degreeProgram t (ap3 (demand cap extra) t k x) x))) :=
    anchor_factorial_guard Uk Vk (inst1 Rk x) Λ (num 10) (num 16) two _ (pw two (b+num 5)) _ reachκ
      (by ipra_le!)
      (dyadic_high _ _ (b+num 5) (by ipra_le! with [hM]))
      (geometric_le_factorial _ (inst1 Rk x) _ hC' (le_trans hR hn0M))
  -- the precision of the change of centre
  have g7 : Γ ⊢[PRAAx] le (Λ*pw two (succ (succ (succ (k+two)+b)))) (pw two (inst1 pk x)) :=
    le_trans (mul_le_mul_right _ (binary_length_correct Λ).andE₁)
      (le_congr (pw_add two (binaryLength Λ) _) (.eqRefl _)
        (pw_le_pw_exp one_le_two (by ipra_le! with [hq, hkH])))
  unfold anchorGuards
  exact .andI g1 (.andI g2 (.andI g3 (.andI g4 (.andI g5 (.andI g6 g7)))))

/-! ### The positive stages of the schedule -/

/-- **The anchor guards at every stage `0 < t < T` of the backward schedule**, from one lower bound
`5·n0 ≤ P` of the final precision and the lower bound of `pk(x)`. -/
theorem anchor_guards_of_schedule (Rk pk : PTm 1) (cap : PTm 2) (extra : PTm 3)
    (Uk Vk Λ b n0 T P x : PTm n)
    (reachκ : Γ ⊢[PRAAx] le (Uk*num 64) (inst1 Rk x*(Vk*one)))
    (hC : Γ ⊢[PRAAx] le (two*(Λ*pw two (b+num 9))) (pw two n0))
    (hR : Γ ⊢[PRAAx] le (num 16*inst1 Rk x) n0)
    (hn0 : Γ ⊢[PRAAx] le one n0)
    (hP : Γ ⊢[PRAAx] le (num 5*n0) P)
    (hq : Γ ⊢[PRAAx] le (binaryLength Λ+(horizon (demand cap extra) T P (succ zero) x+(b+num 5)))
      (inst1 pk x)) :
    Γ ⊢[PRAAx] anchorGuardPath Rk pk (demand cap extra) Uk Vk Λ b T P x := by
  unfold anchorGuardPath
  ipra_enter [hlt, hpos] with [reachκ, hC, hR, hn0, hP, hq] using [subst_inst1, PTm.subst_num,
    subst_binaryLength, subst_horizon]
  have hk := le_trans hP
    (final_le_horizon cap extra (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x))
  have hpH := le_congr
    (horizon_step (demand cap extra) (Syn.shift T) (Syn.shift P) (var 0) (Syn.shift x) hlt) (.eqRefl _)
    (horizon_antitone cap extra (Syn.shift T) (Syn.shift P) (Syn.shift x) (succ zero) (var 0) hpos)
  exact anchor_guards_at_stage Rk pk cap extra _ _ _ _ _ _ (var 0) _ (Syn.shift x) reachκ hC hR hn0 hk
    (horizon_antitone cap extra (Syn.shift T) (Syn.shift P) (Syn.shift x) (succ zero) (succ (var 0))
      (Common.one_le_succ (var 0))) hpH hq

/-! ### An explicit threshold -/

/-- `⌈log₂(2Λ·2^(b+9))⌉ + 16·R + 1`: a demand threshold for the anchor guards. -/
def anchorFloor (R Λ b : PTm n) : PTm n := binaryLength (two*(Λ*pw two (b+num 9)))+num 16*R+one
ipra_subst anchorFloor [subst_binaryLength]

/-- **The anchor guards along the stage path from `5·anchorFloor R Λ b ≤ P`.** -/
theorem anchor_guards_of_floor (Rk pk : PTm 1) (cap : PTm 2) (extra : PTm 3)
    (Uk Vk Λ b T P x : PTm n)
    (reachκ : Γ ⊢[PRAAx] le (Uk*num 64) (inst1 Rk x*(Vk*one)))
    (hP : Γ ⊢[PRAAx] le (num 5*anchorFloor (inst1 Rk x) Λ b) P)
    (hq : Γ ⊢[PRAAx] le (binaryLength Λ+(horizon (demand cap extra) T P (succ zero) x+(b+num 5)))
      (inst1 pk x)) :
    Γ ⊢[PRAAx] anchorGuardPath Rk pk (demand cap extra) Uk Vk Λ b T P x := by
  have h1 : Γ ⊢[PRAAx] le (binaryLength (two*(Λ*pw two (b+num 9)))) (anchorFloor (inst1 Rk x) Λ b) := by
    unfold anchorFloor; ipra_le!
  have h2 : Γ ⊢[PRAAx] le (num 16*inst1 Rk x) (anchorFloor (inst1 Rk x) Λ b) := by
    unfold anchorFloor; ipra_le!
  have h3 : Γ ⊢[PRAAx] le one (anchorFloor (inst1 Rk x) Λ b) := by
    unfold anchorFloor; ipra_le!
  exact anchor_guards_of_schedule Rk pk cap extra Uk Vk Λ b (anchorFloor (inst1 Rk x) Λ b) T P x reachκ
    (le_trans (binary_length_correct _).andE₁ (pw_le_pw_exp one_le_two h1)) h2 h3 hP hq

#print axioms anchor_guards_at_stage
#print axioms anchor_guards_of_schedule
#print axioms anchor_guards_of_floor

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.ScheduleGuardsAnchor
