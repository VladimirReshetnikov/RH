import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderVariableFiniteTransform
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderCorrectedLocalPolynomial

/-! The exact physical fine mesh has the fixed lower gap 1/a³.
All finite Euler cutoffs use that gap while the sampled rate and the
original names retain each vertex's exact rational representation. -/

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderFixedGapMesh

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianDominantPairAlgebra (radiusPoint)
open GaussianExponentialReference (unit_monotone)
open GaussianRationalDistanceOrder (distance_radius_mono distance_triangle_same)
open GaussianRationalHorner (evaluate)
open GaussianRationalMetric (distanceBounded)
open GaussianRootAdequacySchedule (binary_power_budget)
open GaussianRootSchedule (binaryLength binary_length_correct)
open PrimeRemainderCenterName (source)
open PrimeRemainderCorrectedLocalPolynomial (correctedPolynomial)
open PrimeRemainderEulerMeanRows (strictRightEulerMean)
open PrimeRemainderFineNamedMean (namedTarget)
open PrimeRemainderLocalMeshOperands (meshBase meshIncrement mesh_base_positive mesh_increment_positive
  subst_meshBase subst_meshIncrement)
open PrimeRemainderSignedLocalMean (tailCost)
open PrimeRemainderVariableFiniteEuler (observedMean)
open PrimeRemainderVariableFiniteEulerMesh (finiteCutoff)
open PrimeRemainderVariableFiniteEulerName
  (meanPrecisionAtGap subst_meanPrecisionAtGap realRootClock floors_at_later_clocks_at_gap observed_against_named_mean_paid_at_gap)
open PrimeRemainderVariableFiniteTransform (transformedObservation transform_against_named_target workingPrecision)
open PrincipalRightVaryingMomentName (nameF input momentClock momentCutoff)
open RawCharacterDyadicRate (gap)
open RetainedMobiusRightStripLower (denominatorLinear)
open RetainedVaryingEulerLogRecurrence (namedClock namedCutoff)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def precisionSchema : PTm 7 :=
  meanPrecisionAtGap (var 1) (var 2) (var 3) (meshBase (var 4) (var 6))
    (meshIncrement (var 4) (var 5) (var 6) (var 0)) (pw (var 4) (num 3))

private def precisionBody : PTm 2 :=
  Syn.subst (Matrix.vecCons (var 0) (pairVectorField 5 (var 1))) precisionSchema

private def precisionData (r q d a g S : PTm n) : PTm n := pairVector 5 ![r,q,d,a,g,S]

/-- One retained-name stage pays the finite comparison at every node. -/
def meshPrecision (r q d a g S N : PTm n) : PTm n :=
  binaryLength (two*denominatorLinear (meshBase a S))+
    ap2 (sumF precisionBody) N (precisionData r q d a g S)

private theorem precision_at (r q d a g S j : PTm n) :
    Γ ⊢[PRAAx] inst2 precisionBody j (precisionData r q d a g S) ≐
      meanPrecisionAtGap r q d (meshBase a S) (meshIncrement a g S j) (pw a (num 3)) := by
  have read := subst_pairVector_eq (Γ := Γ) precisionSchema j ![r,q,d,a,g,S]
  change Γ ⊢[PRAAx] inst2 precisionBody j (precisionData r q d a g S) ≐
    Syn.subst ![j,r,q,d,a,g,S] precisionSchema at read
  simpa [precisionSchema,subst_meanPrecisionAtGap,subst_meshBase,subst_meshIncrement] using read

theorem precision_paid_at_node (r q d a g S N j s : PTm n) (hj : Γ ⊢[PRAAx] lt j N)
    (hs : Γ ⊢[PRAAx] le (meshPrecision r q d a g S N) s) :
    Γ ⊢[PRAAx] le (meanPrecisionAtGap r q d (meshBase a S) (meshIncrement a g S j) (pw a (num 3))) s := by
  have cap := le_congr (precision_at r q d a g S j) (.eqRefl _) (term_le_sum precisionBody hj)
  exact le_trans cap (le_trans (le_add_left _ _) hs)

private theorem quotient_paid (r q d a g S N s : PTm n)
    (hs : Γ ⊢[PRAAx] le (meshPrecision r q d a g S N) s) :
    Γ ⊢[PRAAx] le (two*denominatorLinear (meshBase a S)) (unit s) :=
  le_trans (binary_length_correct _).andE₁ (unit_monotone (le_trans (le_add_right _ _) hs))

/-- The observation clock may still depend on the denominator of the
unchanged name, even though the finite cutoff uses only the lower gap. -/
def logClock (s a S X : PTm n) : PTm n :=
  namedClock s X (meshBase a S) zero+momentClock s (pw a (num 3)) zero

theorem gap_at_node (a g S j : PTm n) (hg : Γ ⊢[PRAAx] le one g) :
    let A := pw a (num 3)
    let b := meshBase a S
    let m := meshIncrement a g S j
    Γ ⊢[PRAAx] gap A (b+m) b := by
  intro A b m
  have first : Γ ⊢[PRAAx] le S (g*S) :=
    le_congr (one_mul S) (.eqRefl _) (mul_le_mul_right S hg)
  have hr : Γ ⊢[PRAAx] le b (A*m) :=
    mul_le_mul_left A (le_trans first (le_add_right (g*S) (j*A)))
  exact .andI (le_add_right b m)
    (le_congr (by ipra_ring) (by ipra_ring) (add_le_add_right (A*b) hr))

/-- One finite cutoff controlled by the gap at the coarse center works
for the exact switched observations at all fine rational vertices. -/
theorem observation_against_name_at_mesh
    (r q d a g S N j X floor p s t : PTm n)
    (hq : Γ ⊢[PRAAx] source q d) (ha : Γ ⊢[PRAAx] le one a)
    (hg : Γ ⊢[PRAAx] le one g) (hS : Γ ⊢[PRAAx] le one S) (hj : Γ ⊢[PRAAx] lt j N)
    (hs : Γ ⊢[PRAAx] le (meshPrecision r q d a g S N) s)
    (hX : Γ ⊢[PRAAx] le (finiteCutoff s (pw a (num 3))) X)
    (hf : Γ ⊢[PRAAx] le (momentClock s (pw a (num 3)) zero) floor)
    (hp : Γ ⊢[PRAAx] le (logClock s a S X) p) (ht : Γ ⊢[PRAAx] le s t) :
    let b := meshBase a S
    let m := meshIncrement a g S j
    let K := realRootClock X floor p b m
    let E := ap2 nameF t (input q (b+m) b zero zero b zero)
    Γ ⊢[PRAAx] distanceBounded (observedMean q d (p+num 552) p K b m X)
      (strictRightEulerMean s q d b m E) one (unit r) := by
  intro b m K E
  let A := pw a (num 3)
  have hB := mesh_base_positive a S ha hS
  have hM := mesh_increment_positive a g S j hg hS
  have hStrict : Γ ⊢[PRAAx] lt b (b+m) :=
    le_congr (succ_eq_add_one b).eqSymm (.eqRefl _) (add_le_add_left b hM)
  have hAB : Γ ⊢[PRAAx] le A b :=
    le_congr (Common.mul_one_right A) (.eqRefl _) (mul_le_mul_left A hS)
  have hFloors := floors_at_later_clocks_at_gap b m A X floor p s t
    (le_trans (le_add_right _ _) hX) (le_trans (le_add_right _ _) hp)
    (quotient_paid r q d a g S N s hs)
    (le_trans (le_add_left _ _) hX) (le_trans (le_add_left _ _) hp) hf ht
  exact observed_against_named_mean_paid_at_gap q d b m A X floor p r s t hq hB hStrict
    (pw_one_le ha _) hAB (gap_at_node a g S j hg) (precision_paid_at_node r q d a g S N j s hj hs) hFloors

/-- Pay centering at the exact physical vertex while keeping the
finite Euler cutoff independent of the fine denominator's gap. -/
theorem transformed_observation_at_mesh
    (r q d J a g S N j X floor p c s v : PTm n)
    (hq : Γ ⊢[PRAAx] source q d) (ha : Γ ⊢[PRAAx] le one a)
    (hg : Γ ⊢[PRAAx] le one g) (hS : Γ ⊢[PRAAx] le one S) (hj : Γ ⊢[PRAAx] lt j N)
    (hs : Γ ⊢[PRAAx] le (meshPrecision (workingPrecision r a) q d a g S N) s)
    (hX : Γ ⊢[PRAAx] le (finiteCutoff s (pw a (num 3))) X)
    (hf : Γ ⊢[PRAAx] le (momentClock s (pw a (num 3)) zero) floor)
    (hp : Γ ⊢[PRAAx] le (logClock s a S X) p) (hv : Γ ⊢[PRAAx] le s v) :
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

/-- The finite centered Euler expression reaches the corrected original
polynomial with the same fixed-gap cutoff and one paid dyadic error. -/
theorem finite_mean_against_corrected_polynomial_at_mesh
    (q d J L sBase sTwist a g S T j K X floor p c s v : PTm n)
    (hq : Γ ⊢[PRAAx] source q d) (ha : Γ ⊢[PRAAx] le one a)
    (hg : Γ ⊢[PRAAx] le one g) (hS : Γ ⊢[PRAAx] le one S) (hj : Γ ⊢[PRAAx] le j T)
    (hs : Γ ⊢[PRAAx] le (meshPrecision (workingPrecision (binaryLength (pw S (succ K))) a) q d a g S (succ T)) s)
    (hX : Γ ⊢[PRAAx] le (finiteCutoff s (pw a (num 3))) X)
    (hf : Γ ⊢[PRAAx] le (momentClock s (pw a (num 3)) zero) floor)
    (hp : Γ ⊢[PRAAx] le (logClock s a S X) p) (hv : Γ ⊢[PRAAx] le s v)
    (hNamed : Γ ⊢[PRAAx] distanceBounded (namedTarget s v c q d J a g S j)
      (evaluate (correctedPolynomial q d J L sBase sTwist a g K) (radiusPoint j S))
      (one+(tailCost q d J T K+pw T (succ K))) (pw S (succ K))) :
    Γ ⊢[PRAAx] distanceBounded (transformedObservation q d J a g S j X floor p c)
      (evaluate (correctedPolynomial q d J L sBase sTwist a g K) (radiusPoint j S))
      (one+(one+(tailCost q d J T K+pw T (succ K)))) (pw S (succ K)) := by
  let D := pw S (succ K)
  let r := binaryLength D
  have hD := pw_one_le hS (succ K)
  have hU := unit_positive (Γ := Γ) r
  have finite := transformed_observation_at_mesh r q d J a g S (succ T) j X floor p c s v
    hq ha hg hS (Order.lt_succ_of_le hj) hs hX hf hp hv
  have paid : Γ ⊢[PRAAx] le (one*D) (one*unit r) :=
    mul_le_mul_left one (binary_length_correct D).andE₁
  exact distance_triangle_same _ _ _ _ _ _ hD
    (distance_radius_mono _ _ _ _ _ _ hU hD paid finite) hNamed

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderFixedGapMesh
