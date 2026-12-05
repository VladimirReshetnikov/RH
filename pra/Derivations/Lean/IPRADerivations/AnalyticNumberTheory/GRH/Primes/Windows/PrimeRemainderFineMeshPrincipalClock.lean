import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderFineMeshChartClock

/-! Common principal report floors for all physical vertices, and the
complete signed named comparison with independently later stages. -/

set_option autoImplicit false
set_option maxHeartbeats 950000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderFineMeshPrincipalClock

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit)
open GaussianRationalMetric (distanceBounded)
open GeneratedExponentTables (count)
open PrimeRemainderCenterClock (comparisonClock principal_clock_pays)
open PrimeRemainderEulerMeanAlignment (principalPrecision principalReport)
open PrimeRemainderFineMeshChartClock (meshStage retained_clocks_at_mesh)
open PrimeRemainderFineNamedMean (namedTarget normalized_observation_against_named_mean)
open PrimeRemainderLocalMeshOperands (meshBase meshIncrement subst_meshBase subst_meshIncrement)
open PrimeRemainderPrincipalEulerAlignment (rawPrecision)
open PrimeRemainderPrincipalLogDerivative (reportLength quotientClock)
open PrimeRemainderPrincipalRatioAlignment (workingPrecision)
open PrimeRemainderPrincipalRealLogDerivative (collarScale)
open PrimeRemainderPrincipalSlopeAlignment (reserve)
open PrimeRemainderRetainedDerivativeClock (stepDen valuePrecision)
open PrimeRemainderSignedLocalMean (normalizedObservation)
open PrincipalTaylorStageAgreement (queryStage)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem subst_query_stage {k : ℕ} (σ : Fin n → PTm k) (q J s a u v : PTm n) :
    Syn.subst σ (queryStage q J s a u v) =
      queryStage (Syn.subst σ q) (Syn.subst σ J) (Syn.subst σ s) (Syn.subst σ a) (Syn.subst σ u) (Syn.subst σ v) := by
  simp [queryStage,PrincipalTaylorStageAgreement.observationStage,PrincipalTaylorStageAgreement.firstStage,
    PrincipalTaylorStageAgreement.pairCost,PrincipalTaylorRawTerminalAgreement.subst_cost,
    RetainedLocalComparisonSchedule.degreeStage,RetainedLocalComparisonSchedule.scale,PTm.subst_num]

private def reportCost (q J b m D s : PTm n) : PTm n :=
  queryStage q J s (b+m) zero zero+queryStage q J s (b*D+(m*D+b)) zero zero

ipra_subst reportCost [subst_query_stage,PTm.subst_add,PTm.subst_mul,PTm.subst_zero]

private def reportSchema : PTm 8 :=
  reportCost (var 1) (var 2) (meshBase (var 3) (var 5)) (meshIncrement (var 3) (var 4) (var 5) (var 0))
    (var 6) (var 7)

private def reportBody : PTm 2 :=
  Syn.subst (Matrix.vecCons (var 0) (pairVectorField 6 (var 1))) reportSchema

private def reportData (r q J a g S : PTm n) : PTm n :=
  let b := meshBase a S
  let w := reserve (workingPrecision (rawPrecision r q b) q J) q J
  pairVector 6 ![q,J,a,g,S,stepDen w q J b,valuePrecision w q J b]

private theorem report_at (r q J a g S j : PTm n) :
    Γ ⊢[PRAAx] inst2 reportBody j (reportData r q J a g S) ≐
      principalReport r q J (meshBase a S) (meshIncrement a g S j) := by
  let b := meshBase a S
  let w := reserve (workingPrecision (rawPrecision r q b) q J) q J
  let D := stepDen w q J b
  let s := valuePrecision w q J b
  have read := subst_pairVector_eq (Γ := Γ) reportSchema j ![q,J,a,g,S,D,s]
  change Γ ⊢[PRAAx] inst2 reportBody j (reportData r q J a g S) ≐
    Syn.subst ![j,q,J,a,g,S,D,s] reportSchema at read
  have value : Γ ⊢[PRAAx] inst2 reportBody j (reportData r q J a g S) ≐
      reportCost q J b (meshIncrement a g S j) D s := by
    simpa [reportSchema,subst_reportCost,subst_meshBase,subst_meshIncrement,b] using read
  exact value

/-- The sum of the actual report stages bounds all of them and also
pays the principal point-one quotient in the report stage. -/
def principalMeshStage (r q J a g S N : PTm n) : PTm n :=
  comparisonClock r q J+ap2 (sumF reportBody) N (reportData r q J a g S)

theorem principal_clocks_at_mesh (r q J a g S N j u c : PTm n)
    (hj : Γ ⊢[PRAAx] lt j N) (hu : Γ ⊢[PRAAx] le (principalMeshStage r q J a g S N) u)
    (hc : Γ ⊢[PRAAx] le (comparisonClock r q J) c) :
    let b := meshBase a S
    let m := meshIncrement a g S j
    Γ ⊢[PRAAx] le (principalReport r q J b m) u ⋏
      le (quotientClock r q J) u ⋏ le (quotientClock r q J) (quotientClock c q J) := by
  intro b m
  let C := comparisonClock r q J
  let W := ap2 (sumF reportBody) N (reportData r q J a g S)
  have reportFloor : Γ ⊢[PRAAx] le (principalReport r q J b m) W :=
    le_congr (report_at r q J a g S j) (.eqRefl _) (term_le_sum reportBody hj)
  have atSum : Γ ⊢[PRAAx] le W (principalMeshStage r q J a g S N) := le_add_left W C
  have atCenter : Γ ⊢[PRAAx] le (quotientClock r q J) C := le_add_left _ _
  have reportCenter : Γ ⊢[PRAAx] le C (principalMeshStage r q J a g S N) := le_add_right C W
  exact .andI (le_trans reportFloor (le_trans atSum hu))
    (.andI (le_trans atCenter (le_trans reportCenter hu))
      (le_trans atCenter (le_trans hc (principal_clock_pays c q J))))

/-- The original signed chart observation at every fine vertex uses
the same independently later chart and named stages. -/
theorem signed_observation_against_name_at_mesh
    (r p v c q d J u sBase sTwist a g S N j : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hd : Γ ⊢[PRAAx] Primes.prime d)
    (ho : Γ ⊢[PRAAx] par d ≐ one) (hc : Γ ⊢[PRAAx] gcd q d ≐ one)
    (ha : Γ ⊢[PRAAx] le one a) (hg : Γ ⊢[PRAAx] le one g) (hS : Γ ⊢[PRAAx] le one S)
    (hj : Γ ⊢[PRAAx] lt j N)
    (h3 : Γ ⊢[PRAAx] le (meshBase a S+meshIncrement a g S j) (num 3*meshBase a S))
    (hNear : Γ ⊢[PRAAx] le (collarScale q J*meshIncrement a g S j) (meshBase a S))
    (hBase : Γ ⊢[PRAAx] le (meshStage r q d J a g S N) sBase)
    (hTwist : Γ ⊢[PRAAx] le (meshStage r q d J a g S N) sTwist)
    (hp : Γ ⊢[PRAAx] le (meshStage r q d J a g S N) p)
    (hv : Γ ⊢[PRAAx] le (principalPrecision r q (meshBase a S)) v)
    (hu : Γ ⊢[PRAAx] le (principalMeshStage r q J a g S N) u)
    (hCenter : Γ ⊢[PRAAx] le (comparisonClock r q J) c) :
    let E := pw a (num 3)*(one+one)
    Γ ⊢[PRAAx] distanceBounded (normalizedObservation q d J (reportLength u) sBase sTwist a g S j)
      (namedTarget p v c q d J a g S j) (succ (count q)*(E+E)) (unit r) := by
  have hrc : Γ ⊢[PRAAx] le r c := le_trans (le_add_right _ _) hCenter
  have retained := retained_clocks_at_mesh r p c sBase sTwist q d J a g S N j hj hrc hp hBase hTwist
  have principal := principal_clocks_at_mesh r q J a g S N j u c hj hu hCenter
  exact normalized_observation_against_named_mean r p v c q d J u sBase sTwist a g S j
    hq hd ho hc ha hg hS h3 retained.andE₂.andE₂.andE₁ retained.andE₂.andE₂.andE₂ retained.andE₁ retained.andE₂.andE₁
    hNear hv principal.andE₁ principal.andE₂.andE₁ principal.andE₂.andE₂

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderFineMeshPrincipalClock
