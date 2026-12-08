import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PrimeWindowTowerGuard

/-!
# One stage for the near-one guards of all characters of a level

The stage floor `PrimeWindowTowerGuard.guardStage M e o J S` of the near-one guard depends on the
ordinal `o` of the character. `uniformStage M e J S` is a term that does not contain `o` and
dominates the floor of every ordinal `o < count (M^e)`: it is the maximum of the floor of the
characters with principal square, which does not depend on `o`, and the sum over all ordinals of
the floors of the other case.

* `subst_nonreal_stage`: substitution commutes with
  `PrimeWindowNonrealNewmanGuard.stageFloor`.
* `guard_stage_le_uniform`: `guardStage M e o J S ≤ uniformStage M e J S` for `o < count (M^e)`.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowTowerGuardStage

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.DemandClosure (maximum maximum_left maximum_right maximum_le)
open GeneratedExponentTables (count)
open PrimeWindowTowerGuard (guardStage)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Substitution commutes with the stage floor of the guard for characters whose square is not
principal. -/
theorem subst_nonreal_stage {m : ℕ} (σ : Fin n → PTm m) (q o : PTm n) :
    Syn.subst σ (PrimeWindowNonrealNewmanGuard.stageFloor q o) =
      PrimeWindowNonrealNewmanGuard.stageFloor (Syn.subst σ q) (Syn.subst σ o) := by
  simp [PrimeWindowNonrealNewmanGuard.stageFloor, PrimeWindowNonrealNewmanGuard.threshold,
    RetainedNonrealAxisCenter.shiftedClock, RetainedNonrealAxisCenter.branchClock,
    RetainedNonrealAxisCenter.cutoff, CofinalFactorialEulerProduct.commonFloor,
    CofinalFactorialEulerProduct.cost, NonrealEulerCenterPayment.requiredDenominator,
    PrimeWindowNonrealNewmanGuard.comparisonCap, PrimeWindowNonrealNewmanGuard.squareCap,
    CofinalFactorialEulerProduct.height, PrincipalFactorialEulerProduct.minimum,
    GeneratedCharacterSquare.squareIndex, PrimeWindowNearOneDerivativeBound.derivativeCap,
    GeneratedExponentTables.indexOfRaw, pw, one, two, quo, Foundations.GapDecision.zabs,
    PrincipalFactorialEulerProduct.shortStage, GaussianDyadicRowTail.subst_cutoff]

/-- The stage floor of the second case as a function of the ordinal `var 0` and the level
`var 1`. -/
def stageBody : PTm 2 := PrimeWindowNonrealNewmanGuard.stageFloor (var 1) (var 0)

theorem stage_body_at (o q : PTm n) :
    inst2 stageBody o q = PrimeWindowNonrealNewmanGuard.stageFloor q o := by
  simp [stageBody, inst2, subst_nonreal_stage]

/-- A stage that is at least the guard floor of every ordinal of the level `M^e`. -/
def uniformStage (M e J S : PTm n) : PTm n :=
  maximum (PrimeWindowRealScheduledLogDerivative.stageFloor M e J S)
    (ap2 (sumF stageBody) (count (pw M e)) (pw M e))

/-- **The uniform stage dominates every guard floor.** -/
theorem guard_stage_le_uniform (M e o J S : PTm n) (ho : Γ ⊢[PRAAx] lt o (count (pw M e))) :
    Γ ⊢[PRAAx] le (guardStage M e o J S) (uniformStage M e J S) := by
  have term : Γ ⊢[PRAAx] le (PrimeWindowNonrealNewmanGuard.stageFloor (pw M e) o)
      (ap2 (sumF stageBody) (count (pw M e)) (pw M e)) := by
    have h := sum_term_le (Γ := Γ) stageBody (x := pw M e) ho
    rwa [stage_body_at] at h
  exact maximum_le (maximum_left _ _) (le_trans term (maximum_right _ _))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowTowerGuardStage
