import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaPeriodizedCofinalFourier
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOddPeriodizedSpatialPayment
import IPRADerivations.Analysis.Integration.Moments.Even.GaussianFourierOddIntegerMesh

/-! One cofinal grid for every retained odd Gaussian Fourier mode. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOddPeriodizedCofinalFourier

open_ipra
open LeanProofs.IPRA.Analysis
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianFastValueCut (exponent query_budget)
open GaussianFourierCofinalTransform (Grid initialReference)
open GaussianFourierEnlargedSpatialBudget (enlargedGrid multiplier_grows endpoint_geometry spatial_panels spatial_clock)
open GaussianFourierFrequencyRecurrence (moment)
open GaussianFourierCofinalOddTransform (oddGaussian)
open GaussianFourierOddIntegerMesh (enlarged_odd_integer_mesh_transform_ratio)
open GaussianRadiusExponentialLipschitzRate (factor)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_triangle_scaled_left)
open GaussianRationalHorner (positive_product)
open GaussianRationalMetric (distanceBounded)
open TwistThetaDetectorPanelSchedule (pi_sample_upper)
open TwistThetaFrozenOriginalGrid (frequencyNumerator)
open TwistThetaFrozenSpatialQuadrature (radius cellBudget phasePayment)
open TwistThetaGaussianSchedule (piNumerator piDenominator pi_guard)
open TwistThetaOddPeriodizedFourierFold (spatialCoefficient)
open TwistThetaPeriodizedCofinalFourier (ratioCap chart)
open TwistThetaOddPeriodizedOriginalMoment (spatialNumerator spatialDenominator periodized_to_coarse_moment)
open TwistThetaOddPeriodizedSpatialPayment (enlargement enlargement_positive late_clock spatial_payment)
open TwistThetaPiFrozenArgument (scaleRadius)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (Q.mk _ t)

def phaseClock (t J c d : PTm n) : PTm n := let K := (chart t J c d).height
  exponent (K*(K*cellBudget)) t

def piClock (t J c d x : PTm n) : PTm n :=
  let K := (chart t J c d).height
  exponent (factor (radius J K x)*(two*(J*K))) (phaseClock t J c d)

def panelMultiplier (t J c d : PTm n) : PTm n :=
  let g := chart t J c d
  enlargement t (phaseClock t J c d) g.phaseRadius c g.width g.height (ratioCap J)

def grid (M t J c d x : PTm n) : Grid n :=
  let h := piClock t J c d x
  enlargedGrid M (ratioCap J) t J (two*piNumerator h) (piDenominator h) c d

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
theorem periodized_fourier_at (p t J j c d x y M : PTm n)
    (hJ : Γ ⊢[PRAAx] le one J) (hj : Γ ⊢[PRAAx] le j J)
    (hc : Γ ⊢[PRAAx] le one c) (hd : Γ ⊢[PRAAx] le one d)
    (hmesh : Γ ⊢[PRAAx] le (panelMultiplier t J c d) M)
    (hp : Γ ⊢[PRAAx] le (phasePrecisionFloor (phaseClock t J c d)) p) :
    let g := grid M t J c d x
    let h := piClock t J c d x
    let P := (g.spatialDenominator*g.spatialPanels)*J
    Γ ⊢[PRAAx] distanceBounded (spatialCoefficient p g.clock c d P j g.height)
      (oddGaussian g.clock ((two*piNumerator h)*j) (piDenominator h) c d (initialReference g.cutoff c d))
      (num 6*(two*c)+d+(d*ratioCap J)*num 3) ((two*c)*unit t) := by
  intro g h P
  let s := phaseClock t J c d
  let K := g.height
  let R := g.phaseRadius
  let C := g.width
  let E := g.spatialDenominator
  let N := g.spatialPanels
  let q := g.clock
  let B := ratioCap J
  let e := two*piNumerator h
  let b := piDenominator h
  let A := spatialNumerator q R c C E N J K B
  let D := spatialDenominator q E N J
  have hR : Γ ⊢[PRAAx] le one R := Common.one_le_succ _
  have hbase : Γ ⊢[PRAAx] le one (panelMultiplier t J c d) := enlargement_positive _ _ _ _ _ _ _
  have hM := le_trans hbase hmesh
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
  have fullMesh := le_trans hmesh mesh
  have phaseLater : Γ ⊢[PRAAx] le s q := late_clock t s R c C K B q (le_trans fullMesh hour)
  have coarseStep : Γ ⊢[PRAAx] le (frequencyNumerator h j*C) (b*(E*N)) := by
    have idK : Γ ⊢[PRAAx] frequencyNumerator h j ≐ e*j := by unfold frequencyNumerator e; ipra_ring
    exact le_congr (congrMul idK.eqSymm (.eqRefl _)) (.eqRefl _) panels.andE₂
  have phaseFunds : Γ ⊢[PRAAx] le ((K*(K*cellBudget))*unit t) (unit s) := query_budget (K*(K*cellBudget)) t
  have freeze : Γ ⊢[PRAAx] phasePayment s h j K x :=
    frozen_clock_payment s h J j K x hj (query_budget (factor (radius J K x)*(two*(J*K))) s)
  have spatialFunds : Γ ⊢[PRAAx] le (A*unit t) (num 5*D) :=
    spatial_payment q t s R c C E N J K B hE hJ left fullMesh hour
  have original := periodized_to_coarse_moment p s q h c d C E N J j K x y R B
    hR chartShape.andE₂.andE₁ hE hN hJ hd phaseLater hp chartShape.andE₁ freeze range coarseStep modeRatio
  have hD : Γ ⊢[PRAAx] le one D :=
    positive_product _ _ hE (positive_product _ _ (positive_product _ _ (positive_product _ _ hE hN) hJ) (unit_positive q))
  have combined : Γ ⊢[PRAAx] le (((K*(K*cellBudget))*D+A*unit s)*unit t) (num 6*(unit s*D)) := by
    ipra_le 𝔞 D*sl phaseFunds+𝔞 (unit s)*sl spatialFunds
  have approx := distance_radius_mono _ _ _ _ _ _ (positive_product _ _ (unit_positive s) hD) (unit_positive t) combined original
  have eqK : Γ ⊢[PRAAx] frequencyNumerator h j ≐ e*j := by unfold frequencyNumerator e; ipra_ring
  have read : Γ ⊢[PRAAx] moment q R (frequencyNumerator h j) b one C E N c d ≐ moment q R (e*j) b one C E N c d := by
    ipra_congr (moment (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) (var 8) (var 9) : PTm 10)
      with [.eqRefl q, .eqRefl R, eqK, .eqRefl b, .eqRefl one, .eqRefl C, .eqRefl E, .eqRefl N,
        .eqRefl c, .eqRefl d] using [moment, GaussianFourierMomentGrid.firstMoment, GaussianRationalRiemannRefinement.leftSum,
        GaussianFourierGridTelescope.subst_gridData, GaussianRationalRiemannRefinement.subst_weight,
        GaussianRationalFiniteSum.subst_sum, GaussianRationalMetric.subst_qsub, GaussianRationalHorner.subst_qmul]
  have transform := enlarged_odd_integer_mesh_transform_ratio (fun F => M*F) B t J j e b c d
    (multiplier_grows B t J e b c d M hM) wholeRatio hJ hj he hb hc hd
  let hC₂ := positive_product (Γ := Γ) two c Common.one_le_two hc
  have result := distance_triangle_scaled_left (unit_positive t) hC₂
    (distance_congr (.eqRefl _) read (.eqRefl _) (.eqRefl _) approx)
    transform
  exact distance_congr (.eqRefl _) (.eqRefl _) (by unfold B; ipra_ring)
    (.eqRefl _) result

#print axioms periodized_fourier_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOddPeriodizedCofinalFourier
