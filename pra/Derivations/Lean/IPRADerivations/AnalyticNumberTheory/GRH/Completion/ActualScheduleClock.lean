import IPRADerivations.AnalyticNumberTheory.GRH.Completion.ActualLaplaceStep

/-!
# A concrete demand, degree and cap schedule for the actual Laplace continuation

`ActualLaplaceIteration.actualStageBody` asks, at a stage `t` and a demand `k` of the stage `t+1`,
for three order relations between the demand `p = D(t,k,x)` of the stage `t`, the degree
`d = Dg(t,p,x)` and the cap `B = Bc(t,p,x)` of the germ of the stage `t`:

  `2 · stepTail B (k+2) ≤ d+1`,   `5(d+1) ≤ p`,   `stepClock B (k+2) + 1 + (d+1) ≤ p`.

The cap is read at the demand `p` that the last two relations constrain, and the degree is a
function of `p` while the first relation bounds it from below in terms of `k`. This module gives
programs for which the three relations are theorems.

* The cap does not read the demand: `capProgram cap` for a program `cap : PTm 2` of the stage and
  the datum; `Bc(t,p,x) = cap(t,x)` (`cap_at`).
* With `τ = stepTail (cap(t,x)) (k+2)` (`tail`) and an arbitrary slack program `extra : PTm 3` of
  `(t,k,x)`, put `m = 4τ + k + extra(t,k,x)` (`halfDegree`). The demand is `D(t,k,x) = 10 m`
  (`demand`, `demand_at`).
* The degree is `Dg(t,p,x) = ⌊p/5⌋ ∸ 1` (`degreeProgram`, `degree_at`).

Then `d + 1 = 2m` at `p = D(t,k,x)` (`degree_succ`), and:

* `degree_guard`:    `2 · stepTail B (k+2) ≤ d+1`              (`2τ ≤ 2m`);
* `payment_guard`:   `5(d+1) ≤ p`                              (`10 m = 10 m`);
* `precision_guard`: `stepClock B (k+2) + 1 + (d+1) ≤ p`       (`τ + 2m ≤ 10m`);
* `demand_lower`:    `32 τ + k ≤ p`, the inequality that lets a window defined by the argument
  floor `32 τ + k` grow with the demand (`ActualScheduleWindow`);
* `final_payment`:   `5(Dg(T,P,x)+1) ≤ P` for every final demand `P ≥ 5`.

All statements are object derivations for free terms `t`, `k`, `x`. Nothing is assumed: the
module has no hypotheses.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.ActualScheduleClock

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRootSchedule (binaryLength subst_binaryLength)
open ActualLaplaceStep (stepClock stepTail)
open PrimeRemainderTwoRadiusChain (clock subst_clock)
open PrimeRemainderTwoRadiusPropagation (inputPrecision subst_inputPrecision)

variable {n : ℕ} {Γ : List (Fm PTm n)}

ipra_subst stepClock [subst_inputPrecision, subst_clock]
ipra_subst stepTail [subst_stepClock, subst_binaryLength]

/-! ### The programs -/

/-- The cap of the germ as a stage program in the variables `(stage, demand, datum)`: it reads
the stage and the datum only. -/
def capProgram (cap : PTm 2) : PTm 3 := inst2 cap (var 0) (var 2)

theorem cap_at (cap : PTm 2) (t p x : PTm n) : inst3 (capProgram cap) t p x = inst2 cap t x := by
  show Syn.subst ![t,p,x] (capProgram cap) = _
  simp [capProgram]

/-- The decay exponent of the step at the stage `t` for the demand `k` of the stage `t+1`. -/
def tail (cap : PTm 2) (t k x : PTm n) : PTm n := stepTail (inst2 cap t x) (k+two)
ipra_subst tail [subst_stepTail]

/-- Half of the number of coefficients of the germ of the stage `t`. -/
def halfDegree (cap : PTm 2) (extra : PTm 3) (t k x : PTm n) : PTm n :=
  num 4*tail cap t k x+k+inst3 extra t k x
ipra_subst halfDegree [subst_tail]

/-- The demand at the stage `t` for the demand `k` at the stage `t+1`, in the variables
`(t, k, x)`. -/
def demandBody (cap : PTm 2) (extra : PTm 3) : PTm 3 := num 10*halfDegree cap extra (var 0) (var 1) (var 2)

def demand (cap : PTm 2) (extra : PTm 3) : PR 3 := PTm.toPR (demandBody cap extra)

theorem demand_at (cap : PTm 2) (extra : PTm 3) (t k x : PTm n) :
    Γ ⊢[PRAAx] ap3 (demand cap extra) t k x ≐ num 10*halfDegree cap extra t k x := by
  have e := toPR_eq (Γ := Γ) (demandBody cap extra) ![t,k,x]
  have s : Syn.subst ![t,k,x] (demandBody cap extra) = num 10*halfDegree cap extra t k x := by
    simp [demandBody]
  rw [s] at e
  exact e

/-- The degree of the germ at the demand `p`: `⌊p/5⌋ ∸ 1`, in the variables
`(stage, demand, datum)`. -/
def degreeProgram : PTm 3 := pred (quo (var 1) (num 5))

theorem degree_at (t p x : PTm n) : inst3 degreeProgram t p x = pred (quo p (num 5)) := by
  show Syn.subst ![t,p,x] degreeProgram = _
  simp [degreeProgram]

/-! ### Arithmetic of the schedule -/

private theorem five_succ : Γ ⊢[PRAAx] (num 5 : PTm n) ≐ succ (num 4) := .eqRefl _

/-- `⌊10(4(s+1)+k+e)/5⌋ ∸ 1 + 1 = 2(4(s+1)+k+e)`. -/
private theorem exact_division (s k e p : PTm n) (hp : Γ ⊢[PRAAx] p ≐ num 10*(num 4*(s+one)+k+e)) :
    Γ ⊢[PRAAx] succ (pred (quo p (num 5))) ≐ two*(num 4*(s+one)+k+e) := by
  have hq : Γ ⊢[PRAAx] quo p (num 5) ≐ succ (two*(num 4*s+k+e)+num 7) :=
    Division.quo_eq_mul five_succ (hp.eqTrans (by ipra_ring))
  exact (congrSucc ((congrPred hq).eqTrans (pred_succ _))).eqTrans (by ipra_ring)

/-- The demand, with the tail exponent written as `s + 1`. -/
private theorem demand_expanded (cap : PTm 2) (extra : PTm 3) (t k x : PTm n) :
    Γ ⊢[PRAAx] ap3 (demand cap extra) t k x ≐
      num 10*(num 4*(stepClock (inst2 cap t x) (k+two)+binaryLength (two*(two*(inst2 cap t x+one)))+one)+k+
        inst3 extra t k x) :=
  demand_at cap extra t k x

/-- At the demand of the schedule the germ has `2m` coefficients. -/
theorem degree_succ (cap : PTm 2) (extra : PTm 3) (t k x : PTm n) :
    Γ ⊢[PRAAx] succ (inst3 degreeProgram t (ap3 (demand cap extra) t k x) x) ≐ two*halfDegree cap extra t k x := by
  rw [degree_at]
  exact exact_division _ k _ _ (demand_expanded cap extra t k x)

/-! ### The three clock guards -/

/-- `2 · stepTail B (k+2) ≤ d+1`. -/
theorem degree_guard (cap : PTm 2) (extra : PTm 3) (t k x : PTm n) :
    Γ ⊢[PRAAx] le (two*stepTail (inst3 (capProgram cap) t (ap3 (demand cap extra) t k x) x) (k+two))
      (succ (inst3 degreeProgram t (ap3 (demand cap extra) t k x) x)) := by
  rw [cap_at]
  have below : Γ ⊢[PRAAx] le (two*tail cap t k x) (two*halfDegree cap extra t k x) :=
    le_of_eq_add (d := num 6*tail cap t k x+two*k+two*inst3 extra t k x) (by unfold halfDegree; ipra_ring)
  exact le_congr (.eqRefl _) (degree_succ cap extra t k x).eqSymm below

/-- `5(d+1) ≤ p`. -/
theorem payment_guard (cap : PTm 2) (extra : PTm 3) (t k x : PTm n) :
    Γ ⊢[PRAAx] le (num 5*succ (inst3 degreeProgram t (ap3 (demand cap extra) t k x) x))
      (ap3 (demand cap extra) t k x) := by
  have exact : Γ ⊢[PRAAx] le (num 5*(two*halfDegree cap extra t k x)) (num 10*halfDegree cap extra t k x) :=
    le_of_eq_add (d := zero) (by ipra_ring)
  exact le_congr (congrMul (.eqRefl _) (degree_succ cap extra t k x).eqSymm) (demand_at cap extra t k x).eqSymm exact

/-- `stepClock B (k+2) + 1 + (d+1) ≤ p`. -/
theorem precision_guard (cap : PTm 2) (extra : PTm 3) (t k x : PTm n) :
    Γ ⊢[PRAAx] le (succ (stepClock (inst3 (capProgram cap) t (ap3 (demand cap extra) t k x) x) (k+two))+
        succ (inst3 degreeProgram t (ap3 (demand cap extra) t k x) x))
      (ap3 (demand cap extra) t k x) := by
  rw [cap_at]
  let B := inst2 cap t x
  let s := stepClock B (k+two)
  let b := binaryLength (two*(two*(B+one)))
  let e := inst3 extra t k x
  have below : Γ ⊢[PRAAx] le (succ s+two*(num 4*(s+b+one)+k+e)) (num 10*(num 4*(s+b+one)+k+e)) :=
    le_of_eq_add (d := num 31*s+num 32*b+num 31+num 8*k+num 8*e) (by ipra_ring)
  exact le_congr (congrAdd (.eqRefl _) (degree_succ cap extra t k x).eqSymm)
    (demand_expanded cap extra t k x).eqSymm below

/-- The demand of the stage `t` is at least the argument floor `32 τ + k` of the stage `t+1`. -/
theorem demand_lower (cap : PTm 2) (extra : PTm 3) (t k x : PTm n) :
    Γ ⊢[PRAAx] le (num 32*tail cap t k x+k) (ap3 (demand cap extra) t k x) := by
  have below : Γ ⊢[PRAAx] le (num 32*tail cap t k x+k) (num 10*halfDegree cap extra t k x) :=
    le_of_eq_add (d := num 8*tail cap t k x+num 9*k+num 10*inst3 extra t k x) (by unfold halfDegree; ipra_ring)
  exact le_congr (.eqRefl _) (demand_at cap extra t k x).eqSymm below

/-- At a final demand `P ≥ 5` the degree `⌊P/5⌋ ∸ 1` satisfies `5(d+1) ≤ P`. -/
theorem final_payment (T P x : PTm n) (hP : Γ ⊢[PRAAx] le (num 5) P) :
    Γ ⊢[PRAAx] le (num 5*succ (inst3 degreeProgram T P x)) P := by
  rw [degree_at]
  let q := quo P (num 5)
  have positive : Γ ⊢[PRAAx] le one q :=
    Division.le_quo_of_mul_le five_succ (le_congr (Common.mul_one_right _).eqSymm (.eqRefl _) hP)
  have split : Γ ⊢[PRAAx] q ≐ succ (monus q one) :=
    (eq_add_of_le positive).eqTrans (by ipra_ring)
  have back : Γ ⊢[PRAAx] succ (pred q) ≐ q :=
    (congrSucc ((congrPred split).eqTrans (pred_succ _))).eqTrans split.eqSymm
  exact le_congr (congrMul (.eqRefl _) back.eqSymm) (.eqRefl _) (Division.mul_quo_le five_succ)

#print axioms degree_guard
#print axioms payment_guard
#print axioms precision_guard
#print axioms final_payment

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.ActualScheduleClock
