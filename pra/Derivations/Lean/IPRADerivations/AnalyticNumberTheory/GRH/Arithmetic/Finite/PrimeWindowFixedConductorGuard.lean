import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Finite.PrimeWindowRealFixedConductor
import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Finite.PrimeWindowNonrealNewmanGuard
import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Tables.GeneratedCharacterSquareDecision

/-!
# The near-one guard for nonprincipal characters of a fixed conductor

Take the real and nonreal bounds at the conductor itself. This allows a
near-one estimate at a general fixed modulus, including the modulus 18480
of the ordinary RH reduction. The bounds depend only on the conductor and
chart, and the Taylor stage floor also takes the character ordinal.
-/

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowFixedConductorGuard

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (bounded_radius_mono_one)
open GaussianRationalDistanceOrder (distance_radius_mono_den)
open GaussianRationalHorner (qmul)
open GaussianRationalHornerDerivative (evaluate)
open GaussianRationalLowerBounds (lower)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalReciprocal (reciprocal)
open GeneratedCharacterSquareDecision (square_cases witness)
open GeneratedExponentTables (count)
open PrimeWindowRealFixedConductor (quotientCap radiusDen valueDen)
open PrincipalRawPoleSample (lower_weaken)
open QuadraticRightBoxGrid (centeredVertex)
open QuarticTaylorBudgets (coefficientPrecisionFor)
open RetainedTaylorEvaluationName (scheduled source)
open RetainedTaylorHornerRefinement (tableAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- One scale pays the radius and both conclusion bounds. -/
def threshold (q J : PTm n) : PTm n :=
  valueDen q+radiusDen q J+quotientCap q J+PrimeWindowNonrealNewmanGuard.threshold q

/-- One stage pays both branches of the character-square decision. -/
def stageFloor (q o : PTm n) : PTm n :=
  PrimeWindowRealFixedConductor.stageFloor q+PrimeWindowNonrealNewmanGuard.stageFloor q o

private theorem subst_nonreal_stage {m : ℕ} (σ : Fin n → PTm m) (q o : PTm n) :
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

private def nonrealStageBody : PTm 2 :=
  PrimeWindowNonrealNewmanGuard.stageFloor (var 1) (var 0)

/-- One stage pays the guards for every nonprincipal character of the conductor. -/
def uniformStage (q : PTm n) : PTm n :=
  PrimeWindowRealFixedConductor.stageFloor q+ap2 (sumF nonrealStageBody) (count q) q

theorem stage_le_uniform (q o : PTm n) (ho : Γ ⊢[PRAAx] lt o (count q)) :
    Γ ⊢[PRAAx] le (stageFloor q o) (uniformStage q) := by
  have row : inst2 nonrealStageBody o q = PrimeWindowNonrealNewmanGuard.stageFloor q o := by
    simp [nonrealStageBody, inst2, subst_nonreal_stage]
  exact add_le_add_left (PrimeWindowRealFixedConductor.stageFloor q)
    (by rw [← row]; exact sum_term_le nonrealStageBody ho)

/-- At any conductor, the value of each nonprincipal character's actual
scheduled table is at least `1/X` in absolute value throughout the disk of
radius `1/X` about one; its logarithmic derivative is at most `X`. -/
theorem scheduled_guard (q o J k w X : PTm n)
    (hw : Γ ⊢[PRAAx] source q o J w) (hX : Γ ⊢[PRAAx] le (threshold q J) X)
    (hk : Γ ⊢[PRAAx] le (stageFloor q o) k)
    (near : Γ ⊢[PRAAx] distanceBounded w (centeredVertex J one zero one zero) one X) :
    let F := scheduled q o J k w
    let D := evaluate (tableAt q o J k (coefficientPrecisionFor q J k)) w
    Γ ⊢[PRAAx] lower F one X ⋏ bounded (qmul D (reciprocal F)) X one := by
  intro F D
  have hq := Common.one_le_of_pos hw.andE₁
  have hB : Γ ⊢[PRAAx] le one (valueDen q) := by unfold valueDen; ipra_pos [hq]
  have hR : Γ ⊢[PRAAx] le one (radiusDen q J) := by unfold radiusDen; ipra_pos [hB]
  have bX : Γ ⊢[PRAAx] le (valueDen q) X := by unfold threshold at hX; ipra_le! with [hX]
  have rX : Γ ⊢[PRAAx] le (radiusDen q J) X := by unfold threshold at hX; ipra_le! with [hX]
  have dX : Γ ⊢[PRAAx] le (quotientCap q J) X := by unfold threshold at hX; ipra_le! with [hX]
  have nonrealX : Γ ⊢[PRAAx] le (PrimeWindowNonrealNewmanGuard.threshold q) X :=
    le_trans (le_add_left _ _) hX
  have realStage : Γ ⊢[PRAAx] le (PrimeWindowRealFixedConductor.stageFloor q) k :=
    le_trans (le_add_right _ _) hk
  have nonrealStage : Γ ⊢[PRAAx] le (PrimeWindowNonrealNewmanGuard.stageFloor q o) k :=
    le_trans (le_add_left _ _) hk
  refine .orE (square_cases q o) ?_ ?_
  · ipra_branch real with [hw, realStage, near, hB, hR, bX, rX, dX]
    have row := PrimeWindowRealFixedConductor.scheduled_guard q o J k w hw real realStage
      (distance_radius_mono_den hR rX near)
    exact .andI (lower_weaken F one X one (valueDen q) (le_trans hB bX) hB
      (by ipra_le! with [bX]) row.andE₁) (bounded_radius_mono_one dX row.andE₂)
  · ipra_branch nonreal with [hw, hq, near, nonrealX, nonrealStage]
    exact PrimeWindowNonrealNewmanGuard.uniform_guard q o (witness q o) J k w X
      hq hw.andE₂.andE₁ nonreal.andE₁ nonreal.andE₂ hw.andE₂.andE₂.andE₁ nonrealX near nonrealStage

#print axioms stage_le_uniform
#print axioms scheduled_guard

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowFixedConductorGuard
