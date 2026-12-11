import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Kernel.RetainedRealAxisCenter
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Kernel.RetainedCenterVertexCollar
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Shared.RetainedTaylorUniformDerivativeBound
import IPRADerivations.Core.OrderTactics

/-!
# A near-one logarithmic-derivative bound at an arbitrary fixed conductor

The named real-character value at one already has an explicit lower bound.
On a smaller rational disk the ordinary scheduled Horner value inherits a
margin, and the uniform Horner derivative bound gives a logarithmic-derivative
cap. The radius and bounds may depend on the conductor and chart. This covers
fixed conductors such as 18480 directly, without a power-modulus hypothesis.
-/

set_option autoImplicit false
set_option maxHeartbeats 950000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowRealFixedConductor

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianExponentialReference (unit_monotone)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_symmetric
  distance_triangle_same)
open GaussianRationalHorner (qmul)
open GaussianRationalHornerDerivative (evaluate)
open GaussianRationalLowerBounds (lower lower_congr inverse_bound)
open GaussianRationalLowerWithError (lower_after_error)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalReciprocal (bounded_product_one reciprocal)
open GaussianRootSchedule (binaryLength binary_length_correct)
open GeneratedRealCharacterDigits (squarePrincipal)
open QuadraticRightBoxGrid (centeredVertex)
open QuarticTaylorBudgets (coefficientPrecisionFor)
open RetainedCenterVertexCollar (vertex_source)
open RetainedRealAxisCenter (centerClock centerData center_lower)
open RetainedTaylorEvaluationName (clock data later_observation nameF sample_at scheduled source)
open RetainedTaylorHornerRefinement (tableAt)
open RetainedTaylorUniformDerivativeBound (derivativeCap scheduled_derivative_bounded)
open RetainedTaylorValueLipschitz (cap scheduled_distance)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The denominator of the guaranteed lower bound of the scheduled value. -/
def valueDen (q : PTm n) : PTm n := num 8*q

/-- The inverse radius of the disk centered at one. -/
def radiusDen (q J : PTm n) : PTm n := (two*valueDen q)*succ (cap q J)

/-- The first stage used in comparisons against the name at one. -/
def stageFloor (q : PTm n) : PTm n := clock (centerClock q+binaryLength (two*valueDen q))

/-- The bound for the logarithmic derivative in this disk. -/
def quotientCap (q J : PTm n) : PTm n := derivativeCap q J*valueDen q

/-- For a real nonprincipal character, the scheduled Horner value near one
has size at least `1/(8q)` and its actual logarithmic derivative is bounded. -/
theorem scheduled_guard (q o J k w : PTm n)
    (hw : Γ ⊢[PRAAx] source q o J w) (real : Γ ⊢[PRAAx] squarePrincipal q o)
    (hk : Γ ⊢[PRAAx] le (stageFloor q) k)
    (near : Γ ⊢[PRAAx] distanceBounded w (centeredVertex J one zero one zero) one (radiusDen q J)) :
    let F := scheduled q o J k w
    let D := evaluate (tableAt q o J k (coefficientPrecisionFor q J k)) w
    Γ ⊢[PRAAx] lower F one (valueDen q) ⋏ bounded (qmul D (reciprocal F)) (quotientCap q J) one := by
  intro F D
  let z := centeredVertex J one zero one zero
  let B := valueDen q
  let R := radiusDen q J
  let s := centerClock q+binaryLength (two*B)
  let A := ap2 nameF s (centerData q o J)
  let V := scheduled q o J k z
  have hq := Common.one_le_of_pos hw.andE₁
  have ho := hw.andE₂.andE₁
  have hB : Γ ⊢[PRAAx] le one B := by unfold B valueDen; ipra_pos [hq]
  have h2B : Γ ⊢[PRAAx] le one (two*B) := by ipra_pos [hB]
  have hR : Γ ⊢[PRAAx] le one R := by unfold R radiusDen; ipra_pos [h2B]
  have hz : Γ ⊢[PRAAx] source q o J z :=
    vertex_source q o J one zero one zero hq ho (le_refl _) (by ipra_le!)
      (by ipra_le!) (zero_le _) (zero_le _)
  have power : Γ ⊢[PRAAx] le (two*B) (unit s) :=
    le_trans (binary_length_correct (two*B)).andE₁ (unit_monotone (le_add_left _ _))
  have atCenter : Γ ⊢[PRAAx] distanceBounded V A one (unit s) :=
    distance_congr (.eqRefl _) (sample_at s q o J z).eqSymm (.eqRefl _) (.eqRefl _)
      (later_observation s k q o J z hz hk)
  have centerError : Γ ⊢[PRAAx] distanceBounded A V one (two*B) :=
    distance_radius_mono _ _ _ _ _ _ (unit_positive s) h2B (by ipra_le! with [power])
      (distance_symmetric _ _ _ _ (unit_positive s) atCenter)
  have spatialError : Γ ⊢[PRAAx] distanceBounded V F one (two*B) :=
    distance_radius_mono _ _ _ _ _ _ hR h2B (by unfold R radiusDen; ipra_le!)
      (distance_symmetric _ _ _ _ hR (scheduled_distance q o J k z w R hz hw hR near))
  have totalError : Γ ⊢[PRAAx] distanceBounded A F one B :=
    distance_radius_mono _ _ _ _ _ _ h2B hB (by ipra_le!)
      (distance_triangle_same A V F one one (two*B) h2B centerError spatialError)
  have margin : Γ ⊢[PRAAx] lower A (one+one) B :=
    lower_congr (.eqRefl _) (by ipra_ring) (.eqRefl _)
      (center_lower q o J s hw.andE₁ ho real (le_add_right _ _))
  have value := lower_after_error A F one one B (le_refl _) hB margin totalError
  have slope := scheduled_derivative_bounded q o J k w hw.andE₁ ho hw.andE₂.andE₂.andE₂
  exact .andI value (bounded_product_one slope (inverse_bound F one B (le_refl _) hB value))

#print axioms scheduled_guard

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowRealFixedConductor
