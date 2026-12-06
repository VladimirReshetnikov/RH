import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderChartCutoffGrowth
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderChosenMeshChart

/-! Use the common polynomially bounded Euler cutoff to reach the
same corrected chart with its original coefficients and stored center. -/

set_option autoImplicit false
set_option maxHeartbeats 700000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderUniformChosenChart

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianDominantPairAlgebra (radiusPoint)
open GaussianRationalDistanceOrder (distance_radius_mono distance_triangle_same)
open GaussianRationalHorner (evaluate)
open GaussianRationalMetric (distanceBounded)
open GaussianRootSchedule (binaryLength binary_length_correct binary_length_minimal)
open GeneratedExponentTables (count)
open PrimeRemainderCenterName (source)
open PrimeRemainderChartCutoffGrowth (chartCutoff chartStage)
open PrimeRemainderChosenMeshChart
  (centerClock chart namedRetainedClock namedPrincipalClock named_against_chart_at_vertex retimingFloor)
open PrimeRemainderFineMeshRadius (coarseFloor fineFloor)
open PrimeRemainderFineMeshStageRetiming (named_target_later_at_mesh retimingCost)
open PrimeRemainderFixedGapMesh (logClock)
open PrimeRemainderLocalMeshOperands (meshBase)
open PrimeRemainderSignedLocalMean (tailCost)
open PrimeRemainderVariableFiniteEulerName (raw_margin_le_uniform_column_cost uniformColumnCost)
open PrimeRemainderVariableFiniteTransform (transformedObservation workingPrecision)
open PrincipalRightVaryingMomentName (momentClock)
open RetainedMobiusRightStripLower (denominatorLinear)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The common Euler stage already pays the retiming of both original names. -/
theorem retiming_floor_le_stage (q a Q K : PTm n) (hQ : Γ ⊢[PRAAx] le one Q) :
    Γ ⊢[PRAAx] le (retimingFloor q a Q K) (chartStage q a Q K) := by
  let A := pw a (num 3)
  let b := meshBase a Q
  let r := succ (binaryLength (pw Q (succ K)))
  let C := succ (count q)
  let F := C*uniformColumnCost b A
  let B := two*denominatorLinear b
  have hAB : Γ ⊢[PRAAx] le A b :=
    le_congr (Common.mul_one_right A) (.eqRefl _) (mul_le_mul_left A hQ)
  have h8 : Γ ⊢[PRAAx] le (num 8*A) (num 128*b) :=
    le_trans (mul_le_mul_left (num 8) hAB)
      (mul_le_mul_right b (le_of_eq_add (d := num 120) (by ipra_ring)))
  have hMargin : Γ ⊢[PRAAx] le (num 8*A) B := by
    have eq : Γ ⊢[PRAAx] num 128*b+num 64 ≐ B := by
      unfold B denominatorLinear GaussianDyadicPrefixBounds.capLinear
      ipra_ring
    exact le_trans h8 (le_congr (.eqRefl _) eq (le_add_right _ _))
  have pay : Γ ⊢[PRAAx] le (retimingCost q a) F := by
    have read : Γ ⊢[PRAAx] C*(num 8*A) ≐ retimingCost q a := by
      unfold retimingCost
      dsimp only [A,C]
      ipra_ring
    exact le_congr read (.eqRefl _)
      (mul_le_mul_left C (le_trans hMargin (raw_margin_le_uniform_column_cost b A)))
  have hLen : Γ ⊢[PRAAx] le (binaryLength (retimingCost q a)) (binaryLength F) := by
    have hPay := le_trans pay (binary_length_correct F).andE₁
    refine .orE (lt_or_le (binaryLength F) (binaryLength (retimingCost q a))) ?_ .hyp0
    exact .botE _ ((binary_length_minimal (retimingCost q a) (binaryLength F) .hyp0).impE hPay.wk)
  exact add_le_add₂ (le_add_right r (binaryLength A)) hLen

/-- At every vertex of the actual fine mesh, the fixed uniform Euler
cutoff reaches the chosen chart after the original Euler names are retimed. -/
theorem finite_against_chart_at_vertex (q d J a g Q K j X floor p v : PTm n)
    (hSrc : Γ ⊢[PRAAx] source q d) (ha : Γ ⊢[PRAAx] le one a) (hg : Γ ⊢[PRAAx] le one g)
    (hQ : Γ ⊢[PRAAx] le one Q) (hj : Γ ⊢[PRAAx] le j K)
    (hA : Γ ⊢[PRAAx] le (coarseFloor q d J g) (pw a (num 3)))
    (hFine : Γ ⊢[PRAAx] le (fineFloor q d J K) Q)
    (hX : Γ ⊢[PRAAx] le (chartCutoff q a Q K) X)
    (hf : Γ ⊢[PRAAx] le (momentClock (chartStage q a Q K) (pw a (num 3)) zero) floor)
    (hp : Γ ⊢[PRAAx] le (logClock (chartStage q a Q K) a Q X) p)
    (hv : Γ ⊢[PRAAx] le (chartStage q a Q K) v) :
    Γ ⊢[PRAAx] distanceBounded
      (transformedObservation q d J a g Q j X floor p (centerClock q J a Q K))
      (evaluate (chart q d J a g Q K) (radiusPoint j Q))
      (one+(one+(tailCost q d J K K+pw K (succ K)))) (pw Q (succ K)) := by
  let D := pw Q (succ K)
  let r := binaryLength D
  let c := centerClock q J a Q K
  let s := chartStage q a Q K
  let t := namedRetainedClock q d J a g Q K
  let w := namedPrincipalClock q a Q K
  have hs := retiming_floor_le_stage q a Q K hQ
  have finite := PrimeRemainderUniformFixedGapMesh.transformed_observation_at_mesh (succ r)
    q d J a g Q j X floor p c s v hSrc ha hg hQ (le_refl _) hX hf hp hv
  have retimed := named_target_later_at_mesh (succ r) s t v w c q d J a g Q j
    hSrc ha hg hQ hs (le_add_left _ _) (le_trans hs hv) (le_add_left _ _)
  have hU := unit_positive (Γ := Γ) (succ r)
  have hD := pw_one_le hQ (succ K)
  have paid : Γ ⊢[PRAAx] le ((one+one)*D) (one*unit (succ r)) :=
    le_congr ((mul_comm D two).eqTrans (congrMul (succ_eq_add_one one) (.eqRefl D)))
      ((pw_succ two r).eqSymm.eqTrans (one_mul _).eqSymm)
      (mul_le_mul_right two (binary_length_correct D).andE₁)
  have joined := distance_radius_mono _ _ _ _ _ _ hU hD paid
    (distance_triangle_same _ _ _ _ _ _ hU finite retimed)
  exact distance_triangle_same _ _ _ _ _ _ hD joined
    (named_against_chart_at_vertex q d J a g Q K j hSrc ha hg hQ hj hA hFine)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderUniformChosenChart
