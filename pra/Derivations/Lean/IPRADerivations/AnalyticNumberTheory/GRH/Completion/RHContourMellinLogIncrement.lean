import IPRADerivations.Analysis.Logarithm.PositiveAxis.Increments.GaussianPositiveRationalLogarithmIncrement

/-! The difference of adjacent stored harmonic logarithms has a
uniform first-order error on the actual Mellin mesh. -/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourMellinLogIncrement

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianFastValueCut (distance_difference_same)
open GaussianPositiveRationalLogarithm (fraction sample)
open GaussianPositiveRationalLogarithmIncrement (errorNumerator errorDenominator increment original_increment)
open GaussianRationalDistanceOrder (distance_radius_mono distance_triangle_same)
open GaussianRationalHorner (positive_product)
open GaussianRationalMetric (distanceBounded qsub)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem log_increment (p a b left right : PTm n) (hb : Γ ⊢[PRAAx] le one b)
    (ha : Γ ⊢[PRAAx] le b a)
    (hLeft : Γ ⊢[PRAAx] distanceBounded left (sample p a b) (num 8) (unit p))
    (hRight : Γ ⊢[PRAAx] distanceBounded right (sample p (a+one) b) (num 8) (unit p)) :
    Γ ⊢[PRAAx] distanceBounded (qsub right left) (fraction one a)
      (unit p+num 18*(b*b)) ((b*b)*unit p) := by
  let U := unit p
  let D := (b*b)*U
  have hU := unit_positive (Γ := Γ) p
  have ha₁ := le_trans hb ha
  have hD := positive_product _ _ (positive_product _ _ hb hb) hU
  have hA := positive_product _ _ ha₁ ha₁
  have oldDen := positive_product _ _ hA (positive_product _ _ hU hU)
  have aa := Common.mul_le_mul ha ha
  have near := distance_difference_same right left _ _ (num 8) (num 8) U hU hRight hLeft
  have phase : Γ ⊢[PRAAx] distanceBounded (qsub right left) (increment p p a b one) (num 16*(b*b)) D :=
    distance_radius_mono _ _ _ _ _ _ hU hD (le_of_eq_add (d := zero) (by dsimp only [D]; ipra_ring)) near
  have model : Γ ⊢[PRAAx] distanceBounded (increment p p a b one) (fraction one a) (U+two*(b*b)) D :=
    distance_radius_mono _ _ _ _ _ _ oldDen hD
      (by dsimp only [errorNumerator,errorDenominator,D,U]; ipra_le (𝔞 (unit p)*𝔞 (unit p)*𝔞 (unit p))*sl aa)
      (original_increment p p a b one ha₁ hb)
  exact GaussianRationalDistanceOrder.distance_congr (.eqRefl _) (.eqRefl _)
    (by dsimp only [D,U]; ipra_ring) (.eqRefl _)
    (distance_triangle_same _ _ _ _ _ _ hD phase model)

#print axioms log_increment

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourMellinLogIncrement
