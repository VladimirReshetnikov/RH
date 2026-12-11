import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaDetectorPanelSchedule
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaPeriodizedSpatialPayment

/-! One cofinal grid compares every retained coefficient of the literal
finite Gaussian periodization with the original Gaussian Fourier model. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaPeriodizedCofinalFourier

open_ipra
open LeanProofs.IPRA.Analysis
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianFastValueCut (exponent query_budget)
open GaussianFourierCofinalTransform (Grid gridWithRatioPanels initialReference)
open GaussianFourierEnlargedSpatialBudget (enlargedGrid multiplier_grows endpoint_geometry spatial_panels spatial_clock)
open GaussianFourierFrequencyMesh (subst_mass)
open GaussianFourierFrequencyRecurrence (mass)
open GaussianFourierGaussianRecurrence (gaussian)
open GaussianFourierIntegerMesh (enlarged_integer_mesh_transform_ratio)
open GaussianRadiusExponentialLipschitzRate (factor)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_triangle_same)
open GaussianRationalHorner (positive_product)
open GaussianRationalMetric (distanceBounded)
open TwistThetaDetectorPanelSchedule (pi_sample_upper)
open TwistThetaFrozenOriginalGrid (frequencyNumerator)
open TwistThetaFrozenSpatialQuadrature (radius cellBudget phasePayment)
open TwistThetaGaussianSchedule (piNumerator piDenominator pi_guard)
open TwistThetaPeriodizedFourierFold (spatialCoefficient)
open TwistThetaPeriodizedOriginalMass (spatialNumerator spatialDenominator periodized_to_coarse_mass)
open TwistThetaPeriodizedSpatialPayment (enlargement enlargement_positive late_clock spatial_payment)
open TwistThetaPiFrozenArgument (scaleRadius)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (Q.mk _ t)

def ratioCap (J : PTm n) : PTm n := num 8*J

def chart (t J c d : PTm n) : Grid n :=
  gridWithRatioPanels id (ratioCap J) t one one c d

def phaseClock (t J c d : PTm n) : PTm n := exponent ((chart t J c d).height*cellBudget) t

def piClock (t J c d x : PTm n) : PTm n :=
  let K := (chart t J c d).height
  exponent (factor (radius J K x)*(two*(J*K))) (phaseClock t J c d)

def panelMultiplier (t J c d : PTm n) : PTm n :=
  let g := chart t J c d
  enlargement t (phaseClock t J c d) g.phaseRadius c g.width g.height (ratioCap J)

def grid (t J c d x : PTm n) : Grid n :=
  let h := piClock t J c d x
  enlargedGrid (panelMultiplier t J c d) (ratioCap J) t J (two*piNumerator h) (piDenominator h) c d

private theorem frozen_clock_payment (s h J j K x : PTm n)
    (hj : Γ ⊢[PRAAx] le j J)
    (pay : Γ ⊢[PRAAx] le ((factor (radius J K x)*(two*(J*K)))*unit s) (unit h)) :
    Γ ⊢[PRAAx] phasePayment s h j K x := by
  have gain : Γ ⊢[PRAAx] le (two*(j*K)) (two*(J*K)) :=
    mul_le_mul_left two (mul_le_mul_right K hj)
  have scaled : Γ ⊢[PRAAx] le (radius j K x) (radius J K x) :=
    mul_le_mul_right (GaussianNameBounds.U TwistThetaPiFrozenArgument.piF x) gain
  have regular : Γ ⊢[PRAAx] le (factor (radius j K x)) (factor (radius J K x)) :=
    GaussianFactorBudget.power_monotone_length _ _ _ (by ipra_le 2) scaled
  exact le_trans (mul_le_mul_right (unit s) (Common.mul_le_mul regular gain)) pay

/-- At one set of cofinal clocks, all integer modes up to the prescribed
cutoff have the literal Gaussian Fourier coefficients to dyadic accuracy.
The Gaussian parameter, spatial cutoff, and rational π clock are chosen
before the common panel count and before reading an individual mode. -/
theorem periodized_fourier_at (p t J j c d x y : PTm n)
    (hJ : Γ ⊢[PRAAx] le one J) (hj : Γ ⊢[PRAAx] le j J)
    (hc : Γ ⊢[PRAAx] le one c) (hd : Γ ⊢[PRAAx] le one d)
    (hp : Γ ⊢[PRAAx] le (phasePrecisionFloor (phaseClock t J c d)) p) :
    let g := grid t J c d x
    let h := piClock t J c d x
    let P := (g.spatialDenominator*g.spatialPanels)*J
    Γ ⊢[PRAAx] distanceBounded (spatialCoefficient p g.clock c d P j g.height)
      (gaussian g.clock ((two*piNumerator h)*j) (piDenominator h) c d (initialReference g.cutoff c d))
      (num 9) (unit t) := by
  intro g h P
  let s := phaseClock t J c d
  let K := g.height
  let R := g.phaseRadius
  let C := g.width
  let E := g.spatialDenominator
  let N := g.spatialPanels
  let q := g.clock
  let B := ratioCap J
  let M := panelMultiplier t J c d
  let e := two*piNumerator h
  let b := piDenominator h
  let A := spatialNumerator q R c C E N J K B
  let D := spatialDenominator q E N J
  have hR : Γ ⊢[PRAAx] le one R := Common.one_le_succ _
  have hM : Γ ⊢[PRAAx] le one M := enlargement_positive _ _ _ _ _ _ _
  have hb : Γ ⊢[PRAAx] le one b := (pi_guard h).andE₁
  have he : Γ ⊢[PRAAx] le one e := by
    have hπ := (pi_guard (Γ := Γ) h).andE₂
    change Γ ⊢[PRAAx] le (two*b) (piNumerator h) at hπ
    unfold e
    ipra_le 3+4*sl hb+2*sl hπ
  have wholeRatio : Γ ⊢[PRAAx] le (J*e) (B*b) := by
    have hπ := pi_sample_upper (Γ := Γ) h
    change Γ ⊢[PRAAx] le (piNumerator h) (num 4*b) at hπ
    unfold e B ratioCap
    ipra_le 2*𝔞 J*sl hπ
  have modeRatio : Γ ⊢[PRAAx] le (frequencyNumerator h j) (B*b) :=
    le_trans (mul_le_mul_right e hj) wholeRatio
  have range : Γ ⊢[PRAAx] le (frequencyNumerator h j*K) (R*b) := by
    change Γ ⊢[PRAAx] le (frequencyNumerator h j*K) (succ (B*K)*b)
    ipra_le 𝔞 K*sl modeRatio+𝔞 b
  have chartShape := endpoint_geometry (Γ := Γ) M B t J e b c d hd
  have left : Γ ⊢[PRAAx] le (num 12*unit t) E := chartShape.andE₂.andE₂
  have hE : Γ ⊢[PRAAx] le one E := by
    have u := unit_positive (Γ := Γ) t
    exact le_trans (by ipra_le 11+12*sl u) left
  have panels := spatial_panels (Γ := Γ) M B t J j e b c d hM hJ he hb hj hd
  have mesh : Γ ⊢[PRAAx] le M N := panels.andE₁
  have hour : Γ ⊢[PRAAx] le N (unit q) := spatial_clock M B t J e b c d
  have hN := le_trans hM mesh
  have phaseLater : Γ ⊢[PRAAx] le s q := late_clock t s R c C K B q (le_trans mesh hour)
  have coarseStep : Γ ⊢[PRAAx] le (frequencyNumerator h j*C) (b*(E*N)) := by
    have idK : Γ ⊢[PRAAx] frequencyNumerator h j ≐ e*j := by unfold frequencyNumerator e; ipra_ring
    exact le_congr (congrMul idK.eqSymm (.eqRefl _)) (.eqRefl _) panels.andE₂
  have phaseFunds : Γ ⊢[PRAAx] le (K*cellBudget*unit t) (unit s) := query_budget (K*cellBudget) t
  have freeze : Γ ⊢[PRAAx] phasePayment s h j K x :=
    frozen_clock_payment s h J j K x hj (query_budget (factor (radius J K x)*(two*(J*K))) s)
  have spatialFunds : Γ ⊢[PRAAx] le (A*unit t) (num 5*D) :=
    spatial_payment q t s R c C E N J K B hE hJ left mesh hour
  have original := periodized_to_coarse_mass p s q h c d C E N J j K x y R B
    hR chartShape.andE₂.andE₁ hE hN hJ hd phaseLater hp chartShape.andE₁ freeze range coarseStep modeRatio
  have hD : Γ ⊢[PRAAx] le one D :=
    positive_product _ _ hE (positive_product _ _ (positive_product _ _ (positive_product _ _ hE hN) hJ) (unit_positive q))
  have combined : Γ ⊢[PRAAx] le (((K*cellBudget)*D+A*unit s)*unit t) (num 6*(unit s*D)) := by
    ipra_le 𝔞 D*sl phaseFunds+𝔞 (unit s)*sl spatialFunds
  have approx := distance_radius_mono _ _ _ _ _ _ (positive_product _ _ (unit_positive s) hD) (unit_positive t) combined original
  have eqK : Γ ⊢[PRAAx] frequencyNumerator h j ≐ e*j := by unfold frequencyNumerator e; ipra_ring
  have read : Γ ⊢[PRAAx] mass q R (frequencyNumerator h j) b one C E N c d ≐ mass q R (e*j) b one C E N c d := by
    ipra_congr (mass (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) (var 8) (var 9) : PTm 10)
      with [.eqRefl q, .eqRefl R, eqK, .eqRefl b, .eqRefl one, .eqRefl C, .eqRefl E, .eqRefl N,
        .eqRefl c, .eqRefl d] using [subst_mass]
  have transform := enlarged_integer_mesh_transform_ratio (fun F => M*F) B t J j e b c d
    (multiplier_grows B t J e b c d M hM) wholeRatio hJ hj he hb hc hd
  exact distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _)
    (distance_triangle_same _ _ _ _ _ _ (unit_positive t)
      (distance_congr (.eqRefl _) read (.eqRefl _) (.eqRefl _) approx) transform)

theorem periodized_fourier (t J j c d x y : PTm n)
    (hJ : Γ ⊢[PRAAx] le one J) (hj : Γ ⊢[PRAAx] le j J)
    (hc : Γ ⊢[PRAAx] le one c) (hd : Γ ⊢[PRAAx] le one d) :
    let g := grid t J c d x
    let h := piClock t J c d x
    let s := phaseClock t J c d
    let P := (g.spatialDenominator*g.spatialPanels)*J
    Γ ⊢[PRAAx] distanceBounded (spatialCoefficient (phasePrecisionFloor s) g.clock c d P j g.height)
      (gaussian g.clock ((two*piNumerator h)*j) (piDenominator h) c d (initialReference g.cutoff c d))
      (num 9) (unit t) :=
  periodized_fourier_at (phasePrecisionFloor (phaseClock t J c d)) t J j c d x y hJ hj hc hd (le_refl _)

#print axioms periodized_fourier_at
#print axioms periodized_fourier

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaPeriodizedCofinalFourier
