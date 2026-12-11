import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaStripGammaWindow

/-! Norm bounds for literal Gamma-factor observations throughout the
ordinary strip using the same radius cap as on the right edge. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaStripGammaCap

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open GaussianRationalHorner (ofGaussian ofGaussian_represents)
open GaussianRationalMetric (bounded bounded_of_cleared)
open GaussianRationalReciprocal (bound_congr bounded_product)
open TwistThetaGammaStripChart (radius numerator denominator factorSample)
open TwistThetaGammaFloor (gammaSample)
open TwistThetaGammaPiScale (scaleSample)
open TwistThetaRightGammaUniformWindow (factorCap gammaCap scaleCap gamma_sample_cap scale_sample_cap)
open TwistThetaStripGammaWindow (stripFactorQuery stripFactorObservation)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem factor_sample_cap (p q h A D j : PTm n) (B : ZT n)
    (hD : Γ ⊢[PRAAx] le one D) (hA : Γ ⊢[PRAAx] le (two*A) (num 3*D))
    (hB : Γ ⊢[PRAAx] le (zabs B) (h*D)) (hj : Γ ⊢[PRAAx] le j one) :
    Γ ⊢[PRAAx] bounded (factorSample h A D j B p q) (factorCap h) one := by
  let Z := numerator A D j B
  let R := radius h
  let b := denominator D
  let w := ofGaussian Z b
  have chart := TwistThetaGammaFrozenKernel.strip_source h A D j B hD hA hB hj
  have domain := chart.andE₁.andE₂.andE₁
  have disk : Γ ⊢[PRAAx] bounded w R one :=
    bounded_of_cleared _ _ _ _ _ domain.andE₁ (le_refl one)
      (ofGaussian_represents _ _ domain.andE₁) (le_congr (by ipra_ring) (by ipra_ring) domain.andE₂)
  have gamma := gamma_sample_cap p Z R b (num 4) chart
  have scale := scale_sample_cap q R w disk
  exact bound_congr (.eqRefl _) (.eqRefl _) (one_mul one)
    (bounded_product (gammaSample Z R b (num 4) p) (scaleSample R w q) (gammaCap R (num 4)) one
      (scaleCap R) one (le_refl one) (le_refl one) gamma scale)

theorem strip_factor_cap (p h A D j : PTm n) (B : ZT n)
    (hD : Γ ⊢[PRAAx] le one D) (hA : Γ ⊢[PRAAx] le (two*A) (num 3*D))
    (hB : Γ ⊢[PRAAx] le (zabs B) (h*D)) (hj : Γ ⊢[PRAAx] le j one) :
    Γ ⊢[PRAAx] bounded (stripFactorObservation p h A D j B) (factorCap h) one :=
  factor_sample_cap (stripFactorQuery p h A D j B) (stripFactorQuery p h A D j B) h A D j B hD hA hB hj

#print axioms strip_factor_cap

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaStripGammaCap
