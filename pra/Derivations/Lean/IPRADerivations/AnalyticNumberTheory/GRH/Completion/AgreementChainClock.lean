import IPRADerivations.AnalyticNumberTheory.GRH.Completion.AgreementChain

/-!
# An explicit demand schedule for the agreement chain

`AgreementChain.agreement_chain` takes the demand function `D : PR 3` of the backward schedule
(`k_T = P`, `k_t = D(t, k_{t+1}, x)`) with the clocks
`stepDemand (Aw + Aq) d k_{t+1} ≤ k_t` as a hypothesis (`clockInputs`). When the caps are programs
`Aw(t,x)`, `Aq(t,x)` of the stage and the datum and the degree is a program `N(x)` of the datum
(none depends on the demand), the least schedule is a term:

* `chainDemand Aw Aq N : PR 3`, with `chain_demand_at`:
  `D(t,k,x) ≐ stepDemand (Aw(t,x) + Aq(t,x)) (N(x)) k`;
* `clock_inputs`: `clockInputs (onDatum N) (onStage Aw) (onStage Aq) (chainDemand Aw Aq N) T P x`,
  with no hypothesis;
* `demand_step`: for `t < T`,
  `k_t ≐ stepDemand (Aw(t,x) + Aq(t,x)) (N(x)) k_{t+1}`, `k_t = horizon (chainDemand Aw Aq N) T P t x`;
  `demand_final`: `k_T ≐ P`.

`WideTransformPair.stepDemand Mo d k = inputPrecision Mo (clock Mo (k+2) 8) + binaryLength (d+1)`;
with `L = binaryLength Mo` this is `2^9·(k + L + 6) − L − 5 + binaryLength (d+1)`
(`WideTransformPair`, module doc). So the demand at the first chart of a chain of `T` steps with
caps at most `Mo` and degree `N` is about `2^(9T)·(P + L + 6 + binaryLength (N+1)/511)`: the
starting error is the final error raised to the power `512^T`.

Not proved here: nothing is assumed. The closed form of the demand is not derived (only the
recursion `demand_step`).
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.AgreementChainClock

open_ipra exports
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.BackwardDemand (horizon horizon_step horizon_final)
open WideTransformPair (stepDemand subst_stepDemand)
open WideTransformCharts (onDatum on_datum)
open AgreementChainModel (onStage on_stage clockBody)
open AgreementChain (clockInputs)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The demand of the stage `t` for the demand `k` of the stage `t+1`, in the variables
`(t, k, x)`: `stepDemand (Aw(t,x) + Aq(t,x)) (N(x)) k`. -/
def demandBody (Aw Aq : PTm 2) (N : PTm 1) : PTm 3 :=
  stepDemand (onStage Aw+onStage Aq) (onDatum N) (var 1)

/-- The demand function of the chain for caps `Aw(t,x)`, `Aq(t,x)` and the degree `N(x)`. -/
def chainDemand (Aw Aq : PTm 2) (N : PTm 1) : PR 3 := PTm.toPR (demandBody Aw Aq N)

theorem chain_demand_at (Aw Aq : PTm 2) (N : PTm 1) (t k x : PTm n) :
    Γ ⊢[PRAAx] ap3 (chainDemand Aw Aq N) t k x ≐
      stepDemand (inst2 Aw t x+inst2 Aq t x) (inst1 N x) k := by
  have e := toPR_eq (Γ := Γ) (demandBody Aw Aq N) ![t,k,x]
  have e1 : ∀ g : PTm 1, Syn.subst ![t,k,x] (onDatum g) = inst1 g x := fun g => on_datum g t k x
  have e2 : ∀ g : PTm 2, Syn.subst ![t,k,x] (onStage g) = inst2 g t x := fun g => on_stage g t k x
  have s : Syn.subst ![t,k,x] (demandBody Aw Aq N) =
      stepDemand (inst2 Aw t x+inst2 Aq t x) (inst1 N x) k := by
    simp [demandBody, subst_stepDemand, e1, e2]
  rw [s] at e
  exact e

/-- The clock of one stage holds on the explicit schedule. -/
theorem clock_stage (Aw Aq : PTm 2) (N : PTm 1) (t k x : PTm n) :
    Γ ⊢[PRAAx] clockBody (onDatum N) (onStage Aw) (onStage Aq) (chainDemand Aw Aq N) t k x := by
  unfold clockBody
  rw [on_stage, on_stage, on_datum]
  exact le_congr (.eqRefl _) (chain_demand_at Aw Aq N t k x).eqSymm (le_refl _)

/-- **The clocks of the chain on the explicit schedule.** -/
theorem clock_inputs (Aw Aq : PTm 2) (N : PTm 1) (T P x : PTm n) :
    Γ ⊢[PRAAx] clockInputs (onDatum N) (onStage Aw) (onStage Aq) (chainDemand Aw Aq N) T P x := by
  unfold clockInputs
  exact .allI (.impI (clock_stage Aw Aq N (var 0) _ (Syn.shift x)))

/-- The recursion of the demands on the explicit schedule. -/
theorem demand_step (Aw Aq : PTm 2) (N : PTm 1) (T P t x : PTm n) (ht : Γ ⊢[PRAAx] lt t T) :
    Γ ⊢[PRAAx] horizon (chainDemand Aw Aq N) T P t x ≐
      stepDemand (inst2 Aw t x+inst2 Aq t x) (inst1 N x)
        (horizon (chainDemand Aw Aq N) T P (succ t) x) :=
  (horizon_step (chainDemand Aw Aq N) T P t x ht).eqTrans (chain_demand_at Aw Aq N t _ x)

theorem demand_final (Aw Aq : PTm 2) (N : PTm 1) (T P x : PTm n) :
    Γ ⊢[PRAAx] horizon (chainDemand Aw Aq N) T P T x ≐ P :=
  horizon_final _ T P x

#print axioms clock_inputs
#print axioms demand_step

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.AgreementChainClock
