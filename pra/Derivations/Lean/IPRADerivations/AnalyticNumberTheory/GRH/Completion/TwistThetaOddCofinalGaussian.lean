import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOddModeModels

/-! The finite odd periodization and its signed reciprocal Gaussian
mean agree to dyadic accuracy at each actual conductor residue. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOddCofinalGaussian

open_ipra
open LeanProofs.IPRA.Analysis
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianFourierCofinalTransform (initialReference)
open GaussianFourierOddPeriodization (period)
open GaussianRationalDistanceOrder (distance_congr distance_triangle_same)
open GaussianRationalMetric (distanceBounded)
open TwistThetaGaussianSchedule (piNumerator piDenominator pi_guard)
open TwistThetaOddFejerCofinal (precision synthesis_at_residue)
open TwistThetaOddFejerFunding (grid_funded modeFloor accuracyFloor panelFloor)
open TwistThetaOddModeAssembly (signedMean synthesis_model)
open TwistThetaOddModeModels (body model_zero scheduledData coefficient_models)
open TwistThetaOddPeriodizedCofinalFourier (grid phaseClock piClock)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- All three phase requirements and both panel cutoffs are independent
of the address `r`. Use the same finite mesh on both sides. -/
theorem signed_mean_at (p t a F j c d x y M r : PTm n)
    (hc : Γ ⊢[PRAAx] le one c) (hd : Γ ⊢[PRAAx] le one d)
    (hF : Γ ⊢[PRAAx] le one F) (hj : Γ ⊢[PRAAx] le one j) (hr : Γ ⊢[PRAAx] lt r F)
    (modes : Γ ⊢[PRAAx] le (modeFloor t c d) (F*j))
    (accuracy : Γ ⊢[PRAAx] le (accuracyFloor t (F*j) c d) a)
    (mesh : Γ ⊢[PRAAx] le (panelFloor t a (F*j) c d) M)
    (roots : Γ ⊢[PRAAx] le (RetainedCharacterDyadicRadius.phaseClock zero) p)
    (fourier : Γ ⊢[PRAAx] le (phasePrecisionFloor (phaseClock a (F*j) c d)) p) :
    let J := F*j
    let g := grid M a J c d x
    let P := (g.spatialDenominator*g.spatialPanels)*J
    let u := (g.spatialDenominator*g.spatialPanels)*j
    (Γ ⊢[PRAAx] le (precision t P J c d) p) →
    (Γ ⊢[PRAAx] P ≐ F*u ⋏ le one u ⋏ distanceBounded (period g.clock c d P g.height (r*u))
      (signedMean body p F r J (scheduledData M a J c d x)) (num 11) (unit t)) := by
  intro J g P u hp
  let h := piClock a J c d x
  let z := scheduledData M a J c d x
  ipra_rcases grid_funded t a J c d x M hd modes accuracy mesh as ⟨hJ, small, range, _, panels, hour, _, paid⟩
  ipra_rcases synthesis_at_residue p t a F j c d x M r hc hd hj hr modes accuracy mesh hp as ⟨size, hu, _, first⟩
  have models := coefficient_models p t a J c d x y M hJ hc hd (le_trans hJ small) panels paid fourier
  have vanish := model_zero g.clock (two*piNumerator h) (piDenominator h) c d (initialReference g.cutoff c d)
    (pi_guard (Γ := Γ) h).andE₁
  have second := synthesis_model body p g.clock t c d P J g.height F u r z hJ small hF hu size (le_of_lt hr)
    hc hd roots range hour vanish models
  exact .andI size (.andI hu (distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _)
    (distance_triangle_same _ _ _ _ _ _ (unit_positive t) first second)))

#print axioms signed_mean_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOddCofinalGaussian
