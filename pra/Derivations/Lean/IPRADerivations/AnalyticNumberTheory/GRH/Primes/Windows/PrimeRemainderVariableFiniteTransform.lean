import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderVariableFiniteEulerMesh
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderFineNamedMean
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderZerothPoleComparison

/-! The original centered transform of the variable finite Euler mean,
including the exact rational prime factor and the two original charges. -/

set_option autoImplicit false
set_option maxHeartbeats 950000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderVariableFiniteTransform

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianDominantPairAlgebra (radiusPoint)
open GaussianEulerBetaPrimitivePascal (right_product_difference)
open GaussianEulerIncompleteFactorialDenominator (radius_add_same)
open GaussianFastValueCut (distance_difference_same)
open GaussianNameReciprocal (reciprocal_congr)
open GaussianRationalCoefficientScaling (qmul_add)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono)
open GaussianRationalHorner (qadd qmul ofGaussian_canonical)
open GaussianRationalLowerBounds (reciprocal_identity_of_lower)
open GaussianRationalMetric (distanceBounded qsub)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalPowerDifference (distance_refl_zero)
open GaussianRationalQuotientPerturbation (quotient)
open GaussianRationalReciprocal (qone reciprocal)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr qsub_congr)
open GaussianRationalTravelScaling (diagonal_point inverse_radius)
open GaussianReciprocalHorner (qmul_associative qmul_one_right)
open GaussianRootAdequacySchedule (binary_power_budget)
open GaussianRootSchedule (binaryLength)
open PrimeRemainderCenteredTransform (transform)
open PrimeRemainderCenterName (source)
open PrimeRemainderCenterObservation (center)
open PrimeRemainderEulerMeanRows (poleAndConstant strictRightEulerMean)
open PrimeRemainderFineNamedMean (namedTarget)
open PrimeRemainderLocalMeshChartTransform (fine_shift_lower fine_transform_distance)
open PrimeRemainderLocalMeshOperands
  (meshBase meshIncrement mesh_base_positive mesh_increment_positive physical_point_at_ratio)
open PrimeRemainderPhysicalLocalTail (physicalPoint)
open PrimeRemainderSignedLocalMean (meanFactor)
open PrimeRemainderTwistOrdinal (table)
open PrimeRemainderVariableFiniteEuler (observedMean)
open PrimeRemainderVariableFiniteEulerMesh
  (meshPrecision finiteCutoff logClock observation_against_name_at_mesh)
open PrimeRemainderVariableFiniteEulerName (realRootClock)
open PrimeRemainderZerothPoleComparison (radius_reciprocal)
open PrincipalRightVaryingMomentName (nameF input momentClock)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def transformedObservation (q d J a g S j X floor p c : PTm n) : PTm n :=
  let b := meshBase a S
  let m := meshIncrement a g S j
  let K := realRootClock X floor p b m
  transform (qsub (observedMean q d (p+num 552) p K b m X) (poleAndConstant q b m))
    (center c q d J (table q d)) (physicalPoint a g S j)

/-- At the actual mesh rate, the prime contribution has multiplier
1/(t(1+t)), the harmonic charge is 1/(phi(q)t²), and the center
charge is C/t. -/
theorem transform_readback (q a g S j F C : PTm n)
    (ha : Γ ⊢[PRAAx] le one a) (hg : Γ ⊢[PRAAx] le one g) (hS : Γ ⊢[PRAAx] le one S) :
    let b := meshBase a S
    let m := meshIncrement a g S j
    let t := physicalPoint a g S j
    let R := radiusPoint b m
    let B := radiusPoint b (b+m)
    Γ ⊢[PRAAx] transform (qsub F (poleAndConstant q b m)) C t ≐
      qsub (qsub (qmul R (qmul B F)) (qmul (meanFactor q) (qmul R R))) (qmul C R) := by
  intro b m t R B
  let H := meanFactor q
  let P := poleAndConstant q b m
  let W := qadd qone t
  let V := reciprocal W
  let U := reciprocal t
  have hb : Γ ⊢[PRAAx] le one b := mesh_base_positive a S ha hS
  have hm : Γ ⊢[PRAAx] le one m := mesh_increment_positive a g S j hg hS
  have hbm : Γ ⊢[PRAAx] le one (b+m) := le_trans hb (le_add_right b m)
  have hT : Γ ⊢[PRAAx] t ≐ radiusPoint m b := physical_point_at_ratio a g S j ha hS
  have invT : Γ ⊢[PRAAx] U ≐ R := (reciprocal_congr hT).eqTrans (radius_reciprocal m b hm hb)
  have hW : Γ ⊢[PRAAx] W ≐ radiusPoint (b+m) b :=
    (qadd_congr (diagonal_point b hb).eqSymm hT).eqTrans (radius_add_same b m b hb)
  have invW : Γ ⊢[PRAAx] V ≐ B := (reciprocal_congr hW).eqTrans (radius_reciprocal (b+m) b hbm hb)
  have rCanon : Γ ⊢[PRAAx] GaussianRationalHorner.canonical R := ofGaussian_canonical _ _ hm
  have timesT : Γ ⊢[PRAAx] qmul R t ≐ qone :=
    (qmul_congr (.eqRefl R) hT).eqTrans (inverse_radius m b hm hb)
  have timesW : Γ ⊢[PRAAx] qmul R W ≐ qadd R qone :=
    (qmul_add R qone t).eqTrans (qadd_congr (qmul_one_right R rCanon) timesT)
  have unitW : Γ ⊢[PRAAx] qmul W V ≐ qone :=
    reciprocal_identity_of_lower W one one (le_refl _) (le_refl _) (fine_shift_lower a g S j ha hS)
  have pole : Γ ⊢[PRAAx] qmul P V ≐ qmul H R := by
    have cancel : Γ ⊢[PRAAx] qmul (qadd R qone) V ≐ R :=
      (qmul_congr timesW.eqSymm (.eqRefl V)).eqTrans ((qmul_associative R W V).eqTrans
        ((qmul_congr (.eqRefl R) unitW).eqTrans (qmul_one_right R rCanon)))
    exact (qmul_congr (qmul_commutative (qadd R qone) H) (.eqRefl V)).eqTrans
      ((qmul_associative H (qadd R qone) V).eqTrans (qmul_congr (.eqRefl H) cancel))
  have prime : Γ ⊢[PRAAx] qmul (qmul F V) U ≐ qmul R (qmul B F) :=
    (qmul_congr (qmul_congr (.eqRefl F) invW) invT).eqTrans
      ((qmul_commutative (qmul F B) R).eqTrans (qmul_congr (.eqRefl R) (qmul_commutative F B)))
  have harmonic : Γ ⊢[PRAAx] qmul (qmul P V) U ≐ qmul H (qmul R R) :=
    (qmul_congr pole invT).eqTrans (qmul_associative H R R)
  have unfoldTransform : Γ ⊢[PRAAx] transform (qsub F P) C t ≐
      qsub (qsub (qmul (qmul F V) U) (qmul (qmul P V) U)) (qmul C U) :=
    (right_product_difference (qmul (qsub F P) V) C U).eqTrans
      (qsub_congr ((qmul_congr (right_product_difference F P V) (.eqRefl U)).eqTrans
        (right_product_difference (qmul F V) (qmul P V) U)) (.eqRefl _))
  exact unfoldTransform.eqTrans (qsub_congr (qsub_congr prime harmonic) (qmul_congr (.eqRefl C) invT))

/-- A finite Euler comparison lifts to the exact centered transform
with loss at most a³ at the physical vertex. -/
theorem transform_against_named_target
    (q d J a g S j X floor p c s v A D : PTm n)
    (ha : Γ ⊢[PRAAx] le one a) (hg : Γ ⊢[PRAAx] le one g) (hS : Γ ⊢[PRAAx] le one S)
    (hD : Γ ⊢[PRAAx] le one D) :
    let b := meshBase a S
    let m := meshIncrement a g S j
    let K := realRootClock X floor p b m
    let E := ap2 nameF v (input q (b+m) b zero zero b zero)
    (Γ ⊢[PRAAx] distanceBounded (observedMean q d (p+num 552) p K b m X)
      (strictRightEulerMean s q d b m E) A D) →
    (Γ ⊢[PRAAx] distanceBounded (transformedObservation q d J a g S j X floor p c)
      (namedTarget s v c q d J a g S j) (pw a (num 3)*A) D) := by
  intro b m K E near
  let F := observedMean q d (p+num 552) p K b m X
  let Y := strictRightEulerMean s q d b m E
  let P := poleAndConstant q b m
  let C := center c q d J (table q d)
  have shifted : Γ ⊢[PRAAx] distanceBounded (qsub F P) (qsub Y P) (A+zero) D :=
    distance_difference_same F P Y P A zero D hD near (distance_refl_zero P D hD)
  have read := fine_transform_distance a g S j (qsub F P) (qsub Y P) C C (A+zero) zero D
    ha hg hS hD shifted (distance_refl_zero C D hD)
  change Γ ⊢[PRAAx] distanceBounded (transform (qsub F P) C (physicalPoint a g S j))
    (transform (qsub Y P) C (physicalPoint a g S j)) (pw a (num 3)*A) D
  exact distance_congr (.eqRefl _) (.eqRefl _)
    (by ipra_ring : Γ ⊢[PRAAx] pw a (num 3)*(A+zero+zero) ≐ pw a (num 3)*A) (.eqRefl D) read

/-- A stronger uncentered tolerance pays the inverse physical radius,
so the centered comparison retains the requested dyadic precision. -/
def workingPrecision (r a : PTm n) : PTm n := r+binaryLength (pw a (num 3))

theorem transformed_observation_at_mesh (r q d J a g S N j X floor p c s v : PTm n)
    (hq : Γ ⊢[PRAAx] source q d) (ha : Γ ⊢[PRAAx] le one a)
    (hg : Γ ⊢[PRAAx] le one g) (hS : Γ ⊢[PRAAx] le one S) (hj : Γ ⊢[PRAAx] lt j N)
    (hs : Γ ⊢[PRAAx] le (meshPrecision (workingPrecision r a) q d a g S N) s)
    (hX : Γ ⊢[PRAAx] le (finiteCutoff s (meshBase a S)) X)
    (hf : Γ ⊢[PRAAx] le (momentClock s (meshBase a S) zero) floor)
    (hp : Γ ⊢[PRAAx] le (logClock s (meshBase a S) X) p) (hv : Γ ⊢[PRAAx] le s v) :
    Γ ⊢[PRAAx] distanceBounded (transformedObservation q d J a g S j X floor p c)
      (namedTarget s v c q d J a g S j) one (unit r) := by
  let u := workingPrecision r a
  have hU := unit_positive (Γ := Γ) u
  have finite := observation_against_name_at_mesh u q d a g S N j X floor p s v hq ha hg hS hj hs hX hf hp hv
  have near := transform_against_named_target q d J a g S j X floor p c s v one (unit u) ha hg hS hU finite
  have pay : Γ ⊢[PRAAx] le ((pw a (num 3)*one)*unit r) (one*unit u) :=
    le_congr (congrMul (Common.mul_one_right _) (.eqRefl (unit r))).eqSymm
      (one_mul _).eqSymm (binary_power_budget (pw a (num 3)) r)
  exact distance_radius_mono _ _ _ _ _ _ hU (unit_positive r) pay near

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderVariableFiniteTransform
