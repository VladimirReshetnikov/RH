import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderFixedGapMesh

/-! The original finite observation reaches the same named value at
every physical mesh vertex using the uniform quadratic mean allowance. -/

set_option autoImplicit false
set_option maxHeartbeats 700000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderUniformFixedGapMesh

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalDistanceOrder (distance_radius_mono)
open GaussianRationalMetric (distanceBounded)
open GaussianRootAdequacySchedule (binary_power_budget)
open PrimeRemainderCenterName (source)
open PrimeRemainderEulerMeanRows (strictRightEulerMean)
open PrimeRemainderFineNamedMean (namedTarget)
open PrimeRemainderFixedGapMesh (gap_at_node logClock)
open PrimeRemainderLocalMeshOperands (meshBase meshIncrement mesh_base_positive mesh_increment_positive)
open PrimeRemainderVariableFiniteEuler (observedMean)
open PrimeRemainderVariableFiniteEulerMesh (finiteCutoff)
open PrimeRemainderVariableFiniteEulerName
  (uniformPrecisionAtGap uniform_quotient_paid realRootClock floors_at_later_clocks_at_gap
    observed_against_named_mean_uniform_paid_at_gap)
open PrimeRemainderVariableFiniteTransform (transformedObservation transform_against_named_target workingPrecision)
open PrincipalRightVaryingMomentName (nameF input momentClock)
open RawCharacterDyadicRate (gap)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The common precision depends on neither the vertex nor the number of vertices. -/
def precision (r q a Q : PTm n) : PTm n :=
  uniformPrecisionAtGap r q (meshBase a Q) (pw a (num 3))

theorem observation_against_name_at_mesh
    (r q d a g Q j X floor p s t : PTm n)
    (hq : Γ ⊢[PRAAx] source q d) (ha : Γ ⊢[PRAAx] le one a)
    (hg : Γ ⊢[PRAAx] le one g) (hQ : Γ ⊢[PRAAx] le one Q)
    (hs : Γ ⊢[PRAAx] le (precision r q a Q) s)
    (hX : Γ ⊢[PRAAx] le (finiteCutoff s (pw a (num 3))) X)
    (hf : Γ ⊢[PRAAx] le (momentClock s (pw a (num 3)) zero) floor)
    (hp : Γ ⊢[PRAAx] le (logClock s a Q X) p) (ht : Γ ⊢[PRAAx] le s t) :
    let b := meshBase a Q
    let m := meshIncrement a g Q j
    let K := realRootClock X floor p b m
    let E := ap2 nameF t (input q (b+m) b zero zero b zero)
    Γ ⊢[PRAAx] distanceBounded (observedMean q d (p+num 552) p K b m X)
      (strictRightEulerMean s q d b m E) one (unit r) := by
  intro b m K E
  let A := pw a (num 3)
  have hB := mesh_base_positive a Q ha hQ
  have hM := mesh_increment_positive a g Q j hg hQ
  have hStrict : Γ ⊢[PRAAx] lt b (b+m) :=
    le_congr (succ_eq_add_one b).eqSymm (.eqRefl _) (add_le_add_left b hM)
  have hAB : Γ ⊢[PRAAx] le A b :=
    le_congr (Common.mul_one_right A) (.eqRefl _) (mul_le_mul_left A hQ)
  have hFloors := floors_at_later_clocks_at_gap b m A X floor p s t
    (le_trans (le_add_right _ _) hX) (le_trans (le_add_right _ _) hp)
    (uniform_quotient_paid r q b A s hs)
    (le_trans (le_add_left _ _) hX) (le_trans (le_add_left _ _) hp) hf ht
  exact observed_against_named_mean_uniform_paid_at_gap q d b m A X floor p r s t hq hB hStrict
    (pw_one_le ha _) hAB (gap_at_node a g Q j hg) hs hFloors

/-- The exactly centered finite observation reaches its original named
target with one requested dyadic error. -/
theorem transformed_observation_at_mesh
    (r q d J a g Q j X floor p c s v : PTm n)
    (hq : Γ ⊢[PRAAx] source q d) (ha : Γ ⊢[PRAAx] le one a)
    (hg : Γ ⊢[PRAAx] le one g) (hQ : Γ ⊢[PRAAx] le one Q)
    (hs : Γ ⊢[PRAAx] le (precision (workingPrecision r a) q a Q) s)
    (hX : Γ ⊢[PRAAx] le (finiteCutoff s (pw a (num 3))) X)
    (hf : Γ ⊢[PRAAx] le (momentClock s (pw a (num 3)) zero) floor)
    (hp : Γ ⊢[PRAAx] le (logClock s a Q X) p) (hv : Γ ⊢[PRAAx] le s v) :
    Γ ⊢[PRAAx] distanceBounded (transformedObservation q d J a g Q j X floor p c)
      (namedTarget s v c q d J a g Q j) one (unit r) := by
  let u := workingPrecision r a
  have hU := unit_positive (Γ := Γ) u
  have finite := observation_against_name_at_mesh u q d a g Q j X floor p s v hq ha hg hQ hs hX hf hp hv
  have near := transform_against_named_target q d J a g Q j X floor p c s v one (unit u) ha hg hQ hU finite
  have pay : Γ ⊢[PRAAx] le ((pw a (num 3)*one)*unit r) (one*unit u) :=
    le_congr (congrMul (Common.mul_one_right _) (.eqRefl (unit r))).eqSymm
      (one_mul _).eqSymm (binary_power_budget (pw a (num 3)) r)
  exact distance_radius_mono _ _ _ _ _ _ hU (unit_positive r) pay near

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderUniformFixedGapMesh
