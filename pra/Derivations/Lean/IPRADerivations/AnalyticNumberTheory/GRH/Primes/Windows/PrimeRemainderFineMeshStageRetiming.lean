import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderFixedGapMesh
import IPRADerivations.Core.BinderTactics

/-! The finite Euler approximation and the original chart use
independently late observations of the same retained and principal names. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderFineMeshStageRetiming

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open GaussianCoefficientNameBounds (unit unit_positive subst_unit)
open GaussianFastValueCut (distance_difference_same)
open GaussianNameArithmetic (sum_distance)
open GaussianNamedDifference (difference_distance)
open GaussianNameEquivalence (point_at_later)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_symmetric distance_triangle_same)
open GaussianRationalHorner (positive_product qadd)
open GaussianRationalMetric (distanceBounded qsub)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalPowerDifference (distance_refl_zero)
open GaussianRationalRiemannRefinement (termsDistance)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianRationalSyntheticDivision (qsub_congr)
open GaussianRootAdequacySchedule (binary_power_budget)
open GaussianRootSchedule (binaryLength)
open GeneratedExponentTables (count subst_count)
open PrimeRemainderCenterName (source)
open PrimeRemainderCenterObservation (center)
open PrimeRemainderEulerMeanRows (retainedRows finalTwist strictRightEulerMean poleAndConstant)
open PrimeRemainderFineNamedMean (namedTarget)
open PrimeRemainderFixedGapMesh (meshPrecision logClock)
open PrimeRemainderLocalMeshChartTransform (fine_transform_distance)
open PrimeRemainderLocalMeshOperands (meshBase meshIncrement mesh_base_positive mesh_increment_positive)
open PrimeRemainderRealMeanRows (retained retained_later row_at rowBody base_retained parameters subst_parameters)
open PrimeRemainderSignedLocalMean (meanFactor mean_factor_bound)
open PrimeRemainderTwistOrdinal (table)
open PrimeRemainderTwistValidity (twist_table_live)
open PrimeRemainderVariableFiniteEulerMesh (finiteCutoff)
open PrimeRemainderVariableFiniteTransform (transformedObservation workingPrecision)
open PrincipalRightVaryingMomentName (nameF input name_pointCN momentClock)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Later stages of both original names give the same normalized mean
at the identical rational argument. -/
theorem strict_right_mean_later (r s t v w q d b m : PTm n)
    (hSrc : Γ ⊢[PRAAx] source q d) (hb : Γ ⊢[PRAAx] le one b) (hm : Γ ⊢[PRAAx] le one m)
    (hs : Γ ⊢[PRAAx] le r s) (ht : Γ ⊢[PRAAx] le r t)
    (hv : Γ ⊢[PRAAx] le r v) (hw : Γ ⊢[PRAAx] le r w) :
    let x := input q (b+m) b zero zero b zero
    Γ ⊢[PRAAx] distanceBounded (strictRightEulerMean s q d b m (ap2 nameF v x))
      (strictRightEulerMean t q d b m (ap2 nameF w x)) (succ (count q)*(num 4+num 4)) (unit r) := by
  intro x
  let N := count q
  let A : PTm n := num 4+num 4
  let U := unit r
  let y := parameters s zero q d zero b m
  let z := parameters t zero q d zero b m
  have hU := unit_positive (Γ := Γ) r
  have hq := hSrc.andE₁
  have hd := hSrc.andE₂.andE₁
  have ho := hSrc.andE₂.andE₂.andE₁
  have hc := hSrc.andE₂.andE₂.andE₂
  have hqd : Γ ⊢[PRAAx] le one (q*d) := positive_product _ _ hq (le_trans Common.one_le_two hd.andE₁)
  have rowDistances : Γ ⊢[PRAAx] termsDistance rowBody rowBody N y z A U := by
    ipra_enter [hi] with [hq,hd,ho,hqd,hb,hm,hs,ht] using
      [N,y,z,A,U,subst_count,subst_parameters,subst_unit,PTm.subst_num,PTm.subst_zero]
    let sh (x : PTm n) := Syn.shift x
    let i : PTm (n+1) := var 0
    let Δ := lt i (count (sh q))::Γ.map Fm.shift
    have coprime : Γ.map Fm.shift ⊢[PRAAx] gcd (sh q) (sh d) ≐ one := by
      simpa only [sh,Syn.shift,Fm.shift,Fm.subst_eq,LeanProofs.IPRA.AnalyticNumberTheory.SievePairSum.subst_gcd',
        one,PTm.subst_succ,PTm.subst_zero] using hc.shift
    let o := entry (table (sh q) (sh d)) i
    have hot := (twist_table_live (sh q) (sh d) i hq hd ho coprime.wk (lt_of_lt_of_le hi (le_succ_self _))).andE₁
    have left := (row_at (Γ := Δ) (sh s) zero (sh q) (sh d) zero (sh b) (sh m) i).eqTrans
      (qsub_congr (base_retained (sh s) zero (sh q) i zero (sh b) (sh m) hi) (.eqRefl _))
    have right := (row_at (Γ := Δ) (sh t) zero (sh q) (sh d) zero (sh b) (sh m) i).eqTrans
      (qsub_congr (base_retained (sh t) zero (sh q) i zero (sh b) (sh m) hi) (.eqRefl _))
    have base := retained_later (sh r) (sh s) (sh t) (sh q) i (sh b) (sh m) hq hb hm hi hs ht
    have twist := retained_later (sh r) (sh s) (sh t) (sh q*sh d) o (sh b) (sh m) hqd hb hm hot hs ht
    exact distance_congr left.eqSymm right.eqSymm (.eqRefl _) (.eqRefl _)
      (difference_distance _ _ _ _ _ _ _ (unit_positive (sh r)) base twist)
  have nearPrefix : Γ ⊢[PRAAx] distanceBounded (retainedRows s q d b m) (retainedRows t q d b m) (N*A) U :=
    GaussianRationalRiemannRefinement.sum_distance rowBody rowBody N y z A U hU rowDistances
  have hStrict : Γ ⊢[PRAAx] lt b (b+m) :=
    le_congr (succ_eq_add_one b).eqSymm (.eqRefl _) (add_le_add_left b hm)
  have cn : Γ ⊢[PRAAx] GaussianEuclideanDistanceName.pointCN nameF x := name_pointCN q (b+m) b zero zero b zero hb hStrict hb
  have first := point_at_later nameF x r v cn hv
  have second := point_at_later nameF x r w cn hw
  have principal : Γ ⊢[PRAAx] distanceBounded (ap2 nameF v x) (ap2 nameF w x) (num 4) U :=
    distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring : Γ ⊢[PRAAx] two+two ≐ num 4) (.eqRefl _)
      (distance_triangle_same _ _ _ _ _ _ hU first (distance_symmetric _ _ _ _ hU second))
  have hoLast := (twist_table_live q d N hq hd ho hc (le_refl (succ N))).andE₁
  have twist := retained_later r s t (q*d) (entry (table q d) N) b m hqd hb hm hoLast hs ht
  have nearLast : Γ ⊢[PRAAx] distanceBounded (qsub (ap2 nameF v x) (finalTwist s q d b m))
      (qsub (ap2 nameF w x) (finalTwist t q d b m)) A U :=
    difference_distance _ _ _ _ _ _ _ hU principal twist
  have near := sum_distance _ _ _ _ _ _ _ hU nearPrefix nearLast
  have total := distance_congr (.eqRefl _) (.eqRefl _) (succ_mul N A).eqSymm (.eqRefl U) near
  exact distance_congr (qmul_commutative (meanFactor q) _) (qmul_commutative (meanFactor q) _)
    (one_mul _) (.eqRefl U) (distance_mul_left_one hU (mean_factor_bound q hq) total)

def retimingCost (q a : PTm n) : PTm n := pw a (num 3)*(succ (count q)*(num 4+num 4))

/-- This late stage depends only on the chart parameters and requested precision. -/
def retimingPrecision (r q a : PTm n) : PTm n := r+binaryLength (retimingCost q a)

/-- The original centered transform uses the same value at all
independently later Euler stages, to the prescribed dyadic accuracy. -/
theorem named_target_later_at_mesh
    (r s t v w c q d J a g S j : PTm n)
    (hSrc : Γ ⊢[PRAAx] source q d) (ha : Γ ⊢[PRAAx] le one a)
    (hg : Γ ⊢[PRAAx] le one g) (hS : Γ ⊢[PRAAx] le one S)
    (hs : Γ ⊢[PRAAx] le (retimingPrecision r q a) s) (ht : Γ ⊢[PRAAx] le (retimingPrecision r q a) t)
    (hv : Γ ⊢[PRAAx] le (retimingPrecision r q a) v) (hw : Γ ⊢[PRAAx] le (retimingPrecision r q a) w) :
    Γ ⊢[PRAAx] distanceBounded (namedTarget s v c q d J a g S j) (namedTarget t w c q d J a g S j) one (unit r) := by
  let u := retimingPrecision r q a
  let U := unit u
  let b := meshBase a S
  let m := meshIncrement a g S j
  let x := input q (b+m) b zero zero b zero
  let P := poleAndConstant q b m
  let C := center c q d J (table q d)
  let A := succ (count q)*(num 4+num 4)
  let E := strictRightEulerMean s q d b m (ap2 nameF v x)
  let F := strictRightEulerMean t q d b m (ap2 nameF w x)
  have hU := unit_positive (Γ := Γ) u
  have mean : Γ ⊢[PRAAx] distanceBounded E F A U :=
    strict_right_mean_later u s t v w q d b m hSrc (mesh_base_positive a S ha hS)
      (mesh_increment_positive a g S j hg hS) hs ht hv hw
  have shifted := distance_difference_same E P F P A zero U hU mean (distance_refl_zero P U hU)
  have near := fine_transform_distance a g S j (qsub E P) (qsub F P) C C (A+zero) zero U
    ha hg hS hU shifted (distance_refl_zero C U hU)
  have simple : Γ ⊢[PRAAx] distanceBounded (namedTarget s v c q d J a g S j) (namedTarget t w c q d J a g S j)
      (retimingCost q a) U :=
    distance_congr (.eqRefl _) (.eqRefl _)
      (by change Γ ⊢[PRAAx] pw a (num 3)*(A+zero+zero) ≐ pw a (num 3)*A; ipra_ring) (.eqRefl _) near
  exact distance_radius_mono _ _ _ _ _ _ hU (unit_positive r)
    (le_congr (.eqRefl _) (one_mul _).eqSymm (binary_power_budget (retimingCost q a) r)) simple

/-- The finite Euler schedule can be chosen independently of the
retained and principal named stages used by the original local chart. -/
theorem transformed_observation_against_chart_stage
    (r q d J a g S N j X floor p c s v sChart vChart : PTm n)
    (hSrc : Γ ⊢[PRAAx] source q d) (ha : Γ ⊢[PRAAx] le one a)
    (hg : Γ ⊢[PRAAx] le one g) (hS : Γ ⊢[PRAAx] le one S) (hj : Γ ⊢[PRAAx] lt j N)
    (hs : Γ ⊢[PRAAx] le (meshPrecision (workingPrecision (succ r) a) q d a g S N) s)
    (hX : Γ ⊢[PRAAx] le (finiteCutoff s (pw a (num 3))) X)
    (hf : Γ ⊢[PRAAx] le (momentClock s (pw a (num 3)) zero) floor)
    (hp : Γ ⊢[PRAAx] le (logClock s a S X) p) (hv : Γ ⊢[PRAAx] le s v)
    (hsLater : Γ ⊢[PRAAx] le (retimingPrecision (succ r) q a) s)
    (hsChart : Γ ⊢[PRAAx] le (retimingPrecision (succ r) q a) sChart)
    (hvChart : Γ ⊢[PRAAx] le (retimingPrecision (succ r) q a) vChart) :
    Γ ⊢[PRAAx] distanceBounded (transformedObservation q d J a g S j X floor p c)
      (namedTarget sChart vChart c q d J a g S j) one (unit r) := by
  have finite := PrimeRemainderFixedGapMesh.transformed_observation_at_mesh (succ r) q d J a g S N j X floor p c s v
    hSrc ha hg hS hj hs hX hf hp hv
  have retimed := named_target_later_at_mesh (succ r) s sChart v vChart c q d J a g S j
    hSrc ha hg hS hsLater hsChart (le_trans hsLater hv) hvChart
  have joined := distance_triangle_same _ _ _ _ _ _ (unit_positive (succ r)) finite retimed
  have price : Γ ⊢[PRAAx] (one+one)*unit r ≐ one*unit (succ r) :=
    (congrMul (succ_eq_add_one one).eqSymm (.eqRefl _)).eqTrans
      ((mul_comm _ _).eqTrans ((pw_succ two r).eqSymm.eqTrans (one_mul _).eqSymm))
  exact distance_radius_mono _ _ _ _ _ _ (unit_positive (succ r)) (unit_positive r)
    (le_of_eq_add (d := zero) (price.eqSymm.eqTrans (add_zero _).eqSymm)) joined

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderFineMeshStageRetiming
