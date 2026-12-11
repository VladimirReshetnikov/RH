import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOddFrozenOriginalGrid

/-! Comparing a literal periodized Fourier coefficient with the
original coarse first-moment quadrature on a common spatial interval. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOddPeriodizedOriginalMoment

open_ipra
open LeanProofs.IPRA.Analysis
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianFourierFrequencyRecurrence (moment)
open GaussianFourierOddSpatialContinuity (firstVariation)
open GaussianFourierOddSpatialRefinement (uniform_to_original_moment)
open GaussianRationalDistanceOrder (distance_triangle_scaled_left)
open GaussianRationalHorner (positive_product)
open GaussianRationalMetric (distanceBounded)
open GaussianReconstructionRoots (distance_triangle)
open TwistThetaFrozenOriginalGrid (frequencyNumerator)
open TwistThetaOddFrozenOriginalGrid (odd_frozen_to_uniform)
open TwistThetaFrozenSpatialQuadrature (cellBudget phasePayment)
open TwistThetaOddFrozenSpatialQuadrature (frozen_spatial_quadrature)
open TwistThetaGaussianSchedule (piDenominator pi_guard)
open TwistThetaOddPeriodizedFourierFold (spatialCoefficient)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The endpoint, retiming, omitted-prefix, and refinement costs with
their common denominator. The independent frozen-phase payment is separate. -/
def spatialNumerator (q R c C E N J K W : PTm n) : PTm n :=
  let P := (E*N)*J
  let U := unit q
  let D := P*U
  (num 20*K*U+num 8*K*K*P)*E+
    (num 12*D+two*(C*firstVariation q R c K W (C*J) P))

def spatialDenominator (q E N J : PTm n) : PTm n := E*(((E*N)*J)*unit q)

/-- The actual Fourier coefficient of the original finite periodization
has the same argument and normalization as the original Fourier quadrature. -/
theorem periodized_to_coarse_moment (p s q h c d C E N J j K x y R W : PTm n)
    (hR : Γ ⊢[PRAAx] le one R) (hC : Γ ⊢[PRAAx] le one C) (hE : Γ ⊢[PRAAx] le one E)
    (hN : Γ ⊢[PRAAx] le one N) (hJ : Γ ⊢[PRAAx] le one J) (hd : Γ ⊢[PRAAx] le one d)
    (hq : Γ ⊢[PRAAx] le s q) (hp : Γ ⊢[PRAAx] le (phasePrecisionFloor s) p)
    (endpoint : Γ ⊢[PRAAx] one+C ≐ E*K) (funded : Γ ⊢[PRAAx] phasePayment s h j K x)
    (cap : Γ ⊢[PRAAx] le (frequencyNumerator h j*K) (R*piDenominator h))
    (step : Γ ⊢[PRAAx] le (frequencyNumerator h j*C) (piDenominator h*(E*N)))
    (ratio : Γ ⊢[PRAAx] le (frequencyNumerator h j) (W*piDenominator h)) :
    let P := (E*N)*J
    let D := spatialDenominator q E N J
    Γ ⊢[PRAAx] distanceBounded (spatialCoefficient p q c d P j K)
      (moment q R (frequencyNumerator h j) (piDenominator h) one C E N c d)
      ((K*(K*cellBudget))*D+spatialNumerator q R c C E N J K W*unit s) (unit s*D) := by
  intro P D
  let k := frequencyNumerator h j
  let b := piDenominator h
  have hb := (pi_guard (Γ := Γ) h).andE₁
  have hP := positive_product (Γ := Γ) (E*N) J (positive_product _ _ hE hN) hJ
  have hU := unit_positive (Γ := Γ) q
  have hPU := positive_product (Γ := Γ) P (unit q) hP hU
  have hD := positive_product (Γ := Γ) E (P*unit q) hE hPU
  have first := frozen_spatial_quadrature p s q h c d P j K x y hP hd hq hp funded
  have second := odd_frozen_to_uniform q h c d P j K x R hP hd hR cap
  have third := uniform_to_original_moment q R k b C E N J c d K W hR hb hC hE hN hJ hd endpoint cap step ratio
  have spatial := distance_triangle_scaled_left hPU hE second third
  exact distance_triangle _ _ _ _ _ _ _ (unit_positive s) hD first spatial

#print axioms periodized_to_coarse_moment

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOddPeriodizedOriginalMoment
