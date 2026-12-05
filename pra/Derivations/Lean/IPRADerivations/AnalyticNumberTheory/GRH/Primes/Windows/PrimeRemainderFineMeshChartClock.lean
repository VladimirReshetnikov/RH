import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderFineNamedMean
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderCenterClock
import IPRADerivations.Core.BinderTactics

/-! A common stage pays the original retained Taylor, progression, and
point-one comparison clocks over the actual finite physical mesh. -/

set_option autoImplicit false
set_option maxHeartbeats 950000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderFineMeshChartClock

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GeneratedExponentTables (count subst_count)
open PrimeRemainderCenterClock (retained_clock_mono)
open PrimeRemainderFineNamedMean (prefixClocks retainedClocks)
open PrimeRemainderLocalMeshNamedRows (retainedFloorClock)
open PrimeRemainderLocalMeshOperands (meshBase meshIncrement subst_meshBase subst_meshIncrement)
open PrimeRemainderRealMeanRows (subst_table)
open PrimeRemainderRetainedLogDerivative (quotientClock)
open PrimeRemainderRetainedRealLogDerivative (progressionPrecision taylorStage subst_progressionPrecision subst_taylorStage)
open PrimeRemainderTwistOrdinal (table)
open RetainedTaylorEvaluationName (clock_cofinal)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem subst_quotientClock {k : ℕ} (σ : Fin n → PTm k) (r q o J : PTm n) :
    Syn.subst σ (quotientClock r q o J) = quotientClock (Syn.subst σ r) (Syn.subst σ q) (Syn.subst σ o) (Syn.subst σ J) := by
  simp [PrimeRemainderRetainedLogDerivative.quotientClock,PrimeRemainderRetainedLogDerivative.quotientCost,
    PrimeRemainderRetainedLogDerivative.floorDenominator,PrimeRemainderRetainedCenterCofinality.workingPrecision,
    PrimeRemainderRetainedCenterCofinality.meshExponent,PrimeRemainderRetainedCenterCofinality.meshError,
    RetainedTaylorUniformDerivativeBound.derivativeCap,RetainedLocalAxisMargin.targetClock,
    RetainedLocalAxisMargin.sourceClock,RetainedLocalAxisMargin.denominator,
    RetainedEulerCenterReadback.stepDenFor,RetainedEulerCenterReadback.lipschitz,RetainedEulerCenterReadback.squareCap,
    RetainedTaylorValueLipschitz.cap,RetainedTaylorUniformValueBound.cap,RetainedCenterChartAgreement.shift,
    RetainedNonrealOrdinateCenter.centerClockFor,RetainedNonrealOrdinateCenter.cutoff,
    NonrealEulerDirectShift.denominator,NonrealEulerCenterPayment.requiredDenominator,
    RetainedEulerCenterReadback.observationFloor,RetainedEulerCenterReadback.branchFloor,
    CofinalFactorialEulerProduct.commonFloor,CofinalFactorialEulerProduct.cost,CofinalFactorialEulerProduct.height,
    PrincipalFactorialEulerAccuracy.minimum,PrincipalFactorialEulerAccuracy.shortStage,
    GeneratedCharacterSquare.squareIndex,GeneratedExponentTables.indexOfRaw,
    LeanProofs.IPRA.Foundations.FilteredEnumeration.rank,PTm.subst_num]

private def chartCost (r q o J b m : PTm n) : PTm n :=
  taylorStage r q o J (b+m) b + (progressionPrecision r q o (b+m) b + quotientClock r q o J)

ipra_subst chartCost [subst_quotientClock,subst_progressionPrecision,subst_taylorStage,PTm.subst_add]

private def pairedCost (r q d J b m i : PTm n) : PTm n :=
  chartCost r q i J b m+chartCost r (q*d) (entry (table q d) i) J b m

ipra_subst pairedCost [subst_chartCost,subst_entry,subst_table,PTm.subst_mul]

private def characterSchema : PTm 7 :=
  pairedCost (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 0)

private def characterBody : PTm 2 :=
  Syn.subst (Matrix.vecCons (var 0) (pairVectorField 5 (var 1))) characterSchema

private def characterData (r q d J b m : PTm n) : PTm n := pairVector 5 ![r,q,d,J,b,m]

private theorem paired_cost_at (r q d J b m i : PTm n) :
    Γ ⊢[PRAAx] inst2 characterBody i (characterData r q d J b m) ≐ pairedCost r q d J b m i := by
  have read := subst_pairVector_eq (Γ := Γ) characterSchema i ![r,q,d,J,b,m]
  change Γ ⊢[PRAAx] inst2 characterBody i (characterData r q d J b m) ≐
    Syn.subst ![i,r,q,d,J,b,m] characterSchema at read
  simpa [characterSchema,subst_pairedCost] using read

/-- At one vertex the finite sum pays both retained charts at every
ordinal and the retained twist of the final principal ordinal. -/
def vertexStage (r q d J b m : PTm n) : PTm n :=
  retainedFloorClock b+ap2 (sumF characterBody) (succ (count q)) (characterData r q d J b m)

ipra_subst vertexStage [PrimeRemainderFineNamedMean.subst_retainedFloorClock,characterData,pairVector,subst_pairT,
  subst_ap2,subst_count,PTm.subst_succ]

private theorem paired_paid (r q d J b m i : PTm n) (hi : Γ ⊢[PRAAx] lt i (succ (count q))) :
    Γ ⊢[PRAAx] le (pairedCost r q d J b m i) (vertexStage r q d J b m) := by
  have h := le_congr (paired_cost_at r q d J b m i) (.eqRefl _) (term_le_sum characterBody hi)
  exact le_trans h (le_add_left _ _)

private theorem clocks_from_cost (r p c s q o J b m T : PTm n)
    (hC : Γ ⊢[PRAAx] le r c) (hP : Γ ⊢[PRAAx] le T p) (hS : Γ ⊢[PRAAx] le T s)
    (hCost : Γ ⊢[PRAAx] le (chartCost r q o J b m) T) :
    Γ ⊢[PRAAx] retainedClocks r p c s q o J b m := by
  let u := taylorStage r q o J (b+m) b
  let v := progressionPrecision r q o (b+m) b
  let w := quotientClock r q o J
  have hu : Γ ⊢[PRAAx] le u T := le_trans (le_add_right u (v+w)) hCost
  have hv : Γ ⊢[PRAAx] le v T := le_trans (le_add_right v w) (le_trans (le_add_left (v+w) u) hCost)
  have hw : Γ ⊢[PRAAx] le w T := le_trans (le_add_left w v) (le_trans (le_add_left (v+w) u) hCost)
  exact .andI (le_trans hu (le_trans hS (clock_cofinal s)))
    (.andI (le_trans hv hP) (.andI (le_trans hw hS) (retained_clock_mono r c q o J hC)))

private theorem prefix_at_vertex (r p c sBase sTwist q d J b m : PTm n)
    (hC : Γ ⊢[PRAAx] le r c) (hP : Γ ⊢[PRAAx] le (vertexStage r q d J b m) p)
    (hBase : Γ ⊢[PRAAx] le (vertexStage r q d J b m) sBase)
    (hTwist : Γ ⊢[PRAAx] le (vertexStage r q d J b m) sTwist) :
    Γ ⊢[PRAAx] prefixClocks r p c sBase sTwist q d J b m := by
  unfold prefixClocks
  ipra_enter [hi] with [hC,hP,hBase,hTwist] using [subst_vertexStage]
  let sh (x : PTm n) := Syn.shift x
  let i : PTm (n+1) := var 0
  let o := entry (table (sh q) (sh d)) i
  let T := vertexStage (sh r) (sh q) (sh d) (sh J) (sh b) (sh m)
  have both := paired_paid (sh r) (sh q) (sh d) (sh J) (sh b) (sh m) i
    (lt_of_lt_of_le hi (le_succ_self _))
  exact .andI
    (clocks_from_cost (sh r) (sh p) (sh c) (sh sBase) (sh q) i (sh J) (sh b) (sh m) T
      hC hP hBase (le_trans (le_add_right _ _) both))
    (clocks_from_cost (sh r) (sh p) (sh c) (sh sTwist) (sh q*sh d) o (sh J) (sh b) (sh m) T
      hC hP hTwist (le_trans (le_add_left _ _) both))

private theorem final_twist_at_vertex (r p c s q d J b m : PTm n)
    (hC : Γ ⊢[PRAAx] le r c) (hP : Γ ⊢[PRAAx] le (vertexStage r q d J b m) p)
    (hS : Γ ⊢[PRAAx] le (vertexStage r q d J b m) s) :
    Γ ⊢[PRAAx] retainedClocks r p c s (q*d) (entry (table q d) (count q)) J b m :=
  clocks_from_cost r p c s (q*d) (entry (table q d) (count q)) J b m (vertexStage r q d J b m)
    hC hP hS (le_trans (le_add_left _ _) (paired_paid r q d J b m (count q) (le_refl _)))

private def meshSchema : PTm 8 :=
  vertexStage (var 1) (var 2) (var 3) (var 4) (meshBase (var 5) (var 7))
    (meshIncrement (var 5) (var 6) (var 7) (var 0))

private def meshBody : PTm 2 :=
  Syn.subst (Matrix.vecCons (var 0) (pairVectorField 6 (var 1))) meshSchema

private def meshData (r q d J a g S : PTm n) : PTm n := pairVector 6 ![r,q,d,J,a,g,S]

/-- One common lower stage for the independent base chart, twist chart,
and progression clocks at every vertex below N. -/
def meshStage (r q d J a g S N : PTm n) : PTm n :=
  ap2 (sumF meshBody) N (meshData r q d J a g S)

theorem vertex_paid_at_mesh (r q d J a g S N j : PTm n) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] le (vertexStage r q d J (meshBase a S) (meshIncrement a g S j)) (meshStage r q d J a g S N) := by
  have read := subst_pairVector_eq (Γ := Γ) meshSchema j ![r,q,d,J,a,g,S]
  change Γ ⊢[PRAAx] inst2 meshBody j (meshData r q d J a g S) ≐
    Syn.subst ![j,r,q,d,J,a,g,S] meshSchema at read
  have value : Γ ⊢[PRAAx] inst2 meshBody j (meshData r q d J a g S) ≐
      vertexStage r q d J (meshBase a S) (meshIncrement a g S j) := by
    simpa [meshSchema,subst_vertexStage,subst_meshBase,subst_meshIncrement] using read
  exact le_congr value (.eqRefl _) (term_le_sum meshBody hj)

/-- The actual original prefix, final twist, and both retained chart
floor clocks are paid at any independently later stages. -/
theorem retained_clocks_at_mesh (r p c sBase sTwist q d J a g S N j : PTm n)
    (hj : Γ ⊢[PRAAx] lt j N) (hC : Γ ⊢[PRAAx] le r c)
    (hP : Γ ⊢[PRAAx] le (meshStage r q d J a g S N) p)
    (hBase : Γ ⊢[PRAAx] le (meshStage r q d J a g S N) sBase)
    (hTwist : Γ ⊢[PRAAx] le (meshStage r q d J a g S N) sTwist) :
    let b := meshBase a S
    let m := meshIncrement a g S j
    Γ ⊢[PRAAx] prefixClocks r p c sBase sTwist q d J b m ⋏
      retainedClocks r p c sTwist (q*d) (entry (table q d) (count q)) J b m ⋏
      le (retainedFloorClock b) sBase ⋏ le (retainedFloorClock b) sTwist := by
  intro b m
  have pay := vertex_paid_at_mesh r q d J a g S N j hj
  have hp := le_trans pay hP
  have hb := le_trans pay hBase
  have ht := le_trans pay hTwist
  have floorAtVertex : Γ ⊢[PRAAx] le (retainedFloorClock b) (vertexStage r q d J b m) := le_add_right _ _
  exact .andI (prefix_at_vertex r p c sBase sTwist q d J b m hC hp hb ht)
    (.andI (final_twist_at_vertex r p c sTwist q d J b m hC hp ht)
      (.andI (le_trans floorAtVertex hb) (le_trans floorAtVertex ht)))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderFineMeshChartClock
