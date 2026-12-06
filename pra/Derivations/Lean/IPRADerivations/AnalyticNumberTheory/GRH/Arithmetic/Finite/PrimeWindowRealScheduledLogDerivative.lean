import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Finite.PrimeWindowRealScheduledDerivative

/-! Uniform lower and logarithmic derivative bounds on the actual
retained scheduled Taylor evaluations near one. -/

set_option autoImplicit false
set_option maxHeartbeats 950000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowRealScheduledLogDerivative

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianExponentialReference (unit_monotone)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_symmetric)
open GaussianRationalHorner (positive_product qmul)
open GaussianRationalLowerBounds (lower inverse_bound)
open GaussianRationalLowerWithError (lower_after_error)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalReciprocal (bounded_product reciprocal)
open GaussianRootSchedule (binaryLength binary_length_correct)
open GeneratedExponentTables (count)
open GeneratedRealCharacterDigits (squarePrincipal)
open PrimeWindowRealFixedMesh (fixed_lower_at)
open PrimeWindowRealFixedNeighborhood (observationClock radiusDenominator)
open PrimeWindowRealScheduledDerivative (derivativeCap derivativePrecision scheduled_bound)
open PrincipalRawPoleSample (lower_weaken)
open QuadraticRightBoxGrid (centeredVertex)
open QuarticTaylorBudgets (coefficientPrecisionFor)
open RetainedAxisGridDistance (withinAxis)
open RetainedCenterVertexCollar (vertex_source)
open RetainedTaylorEvaluationName (clock data later_observation nameF sample_at scheduled)
open RetainedTaylorHornerRefinement (tableAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private abbrev four : PTm n := two*two

/-- A stage floor for both the near-one value margin and the derivative
comparison on the refined original mesh. -/
def stageFloor (M k J S : PTm n) :=
  clock (observationClock M+derivativePrecision (pw M k) J S+binaryLength (num 16*(M*M)))

/-- A logarithmic derivative cap depending only on the fixed conductor. -/
def logDerivativeCap (M : PTm n) := derivativeCap M*(num 16*(M*M))

/-- The original scheduled value has a fixed-conductor lower margin
and its actual Horner derivative divided by that value has a
fixed-conductor upper bound on the near-one rational mesh. -/
theorem scheduled_bounds (M k o J f S H i r : PTm n)
    (hM : Γ ⊢[PRAAx] le two M) (h4 : Γ ⊢[PRAAx] dvd four M) (hk : Γ ⊢[PRAAx] le two k)
    (ho : Γ ⊢[PRAAx] lt o (count (pw M k))) (h : Γ ⊢[PRAAx] squarePrincipal (pw M k) o)
    (hS : Γ ⊢[PRAAx] le one S) (hH : Γ ⊢[PRAAx] le H (num 8))
    (hi₁ : Γ ⊢[PRAAx] le S (num 32*i)) (hi₂ : Γ ⊢[PRAAx] le i (num 4*S))
    (hr : Γ ⊢[PRAAx] lt r (two*(S*H)))
    (near : Γ ⊢[PRAAx] withinAxis S H i r (radiusDenominator M))
    (hf : Γ ⊢[PRAAx] le (stageFloor M k J S) f) :
    let P := pw M k
    let z := centeredVertex J S H i r
    let V := scheduled P o J f z
    let D := GaussianRationalHornerDerivative.evaluate (tableAt P o J f (coefficientPrecisionFor P J f)) z
    Γ ⊢[PRAAx] lower V one (num 16*(M*M)) ⋏ bounded (qmul D (reciprocal V)) (logDerivativeCap M) one := by
  let P := pw M k
  let Q := M*M
  let E := num 16*Q
  let B := num 8*Q
  let z := centeredVertex J S H i r
  let s := observationClock M+derivativePrecision P J S+binaryLength E
  let A := ap2 nameF s (data P o J z)
  let V := scheduled P o J f z
  let D := GaussianRationalHornerDerivative.evaluate (tableAt P o J f (coefficientPrecisionFor P J f)) z
  have hM' := le_of_lt hM
  have hP := pw_one_le hM' k
  have hQ := Common.one_le_mul M M hM' hM'
  have hE := positive_product (num 16) Q (Common.one_le_succ (num 15)) hQ
  have hB := positive_product (num 8) Q (Common.one_le_succ (num 7)) hQ
  have hs : Γ ⊢[PRAAx] le (observationClock M) s :=
    le_trans (le_add_right _ _) (le_add_right _ _)
  have he : Γ ⊢[PRAAx] le E (unit s) :=
    le_trans (binary_length_correct E).andE₁ (unit_monotone (le_add_left _ _))
  have hDer : Γ ⊢[PRAAx] le (clock (derivativePrecision P J S)) f :=
    le_trans (add_le_add_right (num 543) (le_trans (le_add_left _ _) (le_add_right _ _))) hf
  have hz := vertex_source P o J S H i r hP ho hS hi₁ hi₂ (le_of_lt hr) (le_trans hH (le_add_left _ _))
  have base := fixed_lower_at M k o J s S H i r hM h4 hk ho h hs hS hi₁ hi₂ (le_of_lt hr) hH near
  have start : Γ ⊢[PRAAx] lower A (one+one) E :=
    lower_weaken A (one+one) E one B hE hB
      (le_of_eq_add (d := zero) (by dsimp only [E,B,Q]; ipra_ring)) base
  have dist : Γ ⊢[PRAAx] distanceBounded V A one (unit s) :=
    distance_congr (.eqRefl _) (sample_at s P o J z).eqSymm (.eqRefl _) (.eqRefl _)
      (later_observation s f P o J z hz hf)
  have err : Γ ⊢[PRAAx] distanceBounded A V one E :=
    distance_radius_mono _ _ _ _ _ _ (unit_positive s) hE (le_congr (one_mul E).eqSymm (one_mul _).eqSymm he)
      (distance_symmetric _ _ _ _ (unit_positive s) dist)
  have lo := lower_after_error A V one one E (le_refl _) hE start err
  have inv := inverse_bound V one E (le_refl _) hE lo
  have der := scheduled_bound M k o J f S H i r hM h4 hk ho h hS hH hi₁ hi₂ hr hDer
  exact .andI lo (GaussianRationalReciprocal.bound_congr (.eqRefl _) (.eqRefl _) (one_mul one)
    (bounded_product D (reciprocal V) (derivativeCap M) one E one (le_refl _) (le_refl _) der inv))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowRealScheduledLogDerivative
