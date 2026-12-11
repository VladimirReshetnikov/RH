import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaGaussianIntegerSeam
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaGaussianUniformCoefficientBudget
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaPeriodizedCofinalModels

/-! Replace each retained spatial or Fourier coefficient by the
literal named Gaussian at its physical time. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaNamedGaussianBilateral

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit)
open LeanProofs.IPRA.Foundations.SquareRootRelationalCandidates (subst_candidate)
open GaussianRadiusExponentialLipschitzRate (subst_factor)
open GaussianPositiveRationalLogarithm (subst_fraction)
open TwistThetaPeriodizedCofinalModels (subst_initialReference)
open GaussianEulerDecayMesh (observation subst_observation)
open GaussianFourierCofinalTransform (initialReference)
open GaussianFourierMomentCommonGrid (weight)
open GaussianPositiveRationalLogarithm (fraction)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono_same)
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalSyntheticDivision (qmul_congr)
open QSumTactics (qsum_distance_add_same qsum_distance_bounded)
open TwistThetaFejerCesaro (bilateral)
open TwistThetaFrozenGaussianMass (numerator denominator)
open TwistThetaGaussianCoefficientComparison (spatial_coefficient)
open TwistThetaGaussianSchedule (piNumerator piDenominator)
open TwistThetaGaussianUniformCoefficientBudget (spatialError reciprocalError reciprocalUnits spatial_error_monotone
  reciprocal_error_monotone coefficient_units_positive reciprocal_units_positive)
open TwistThetaOriginalGaussian (weightF weightData subst_weightData)
open TwistThetaReciprocalGaussianCoefficient (coefficientUnits normalized_reciprocal_coefficient)
open TwistThetaSqrtPiSnapshot (rootNumerator rootDenominator)

variable {n : ℕ} {Γ : List (Fm PTm n)}

ipra_subst piNumerator [BaselQuadrature.Q, GaussianGammaHalfPiName.meshAt, GaussianGammaHalfPiName.meshIndex,
  GaussianGammaHalfPiName.clearing, GaussianGammaHalfPiName.orderAt, GaussianGammaHalfPiName.orderIndex, WallisFinite.Dm]
ipra_subst piDenominator [GaussianArctangentDivisionAngles.quarterDenominator, GaussianGammaHalfPiName.meshAt,
  GaussianGammaHalfPiName.meshIndex, GaussianGammaHalfPiName.clearing, GaussianGammaHalfPiName.orderAt,
  GaussianGammaHalfPiName.orderIndex, WallisFinite.Dm]
ipra_subst TwistThetaSqrtPiSnapshot.piAddress [GaussianGammaHalfSqrtPi.piClock, GaussianGammaHalfSqrtPi.rootClock]
ipra_subst rootNumerator [subst_candidate, subst_piAddress, subst_piNumerator, subst_piDenominator, GaussianGammaHalfSqrtPi.rootClock]
ipra_subst rootDenominator [unit, GaussianGammaHalfSqrtPi.rootClock]
ipra_subst numerator [subst_rootNumerator]
ipra_subst denominator [subst_rootDenominator]
ipra_subst TwistThetaPiFrozenArgument.scaleRadius [GaussianNameBounds.subst_U]
ipra_subst TwistThetaGaussianUniformCoefficientBudget.argumentCost [subst_factor, subst_scaleRadius]
ipra_subst spatialError [subst_rootDenominator, subst_argumentCost, unit]
ipra_subst coefficientUnits [subst_rootDenominator, unit]
ipra_subst TwistThetaReciprocalGaussianCoefficient.coefficientError [subst_rootDenominator, subst_factor, subst_scaleRadius, unit]
ipra_subst TwistThetaGaussianUniformCoefficientBudget.massError [unit]
ipra_subst TwistThetaGaussianUniformCoefficientBudget.massUnits [unit]
ipra_subst reciprocalError [subst_massError, subst_massUnits, subst_coefficientError, subst_coefficientUnits]
ipra_subst reciprocalUnits [subst_massUnits, subst_coefficientUnits]

def data (p U V x : PTm n) : PTm n := pairVector 3 ![p,U,V,x]
ipra_subst data [pairVector, subst_pairT]

private def term : PTm 5 := ap2 weightF (var 1) (weightData (var 2*var 0) (var 3) (var 4))

def body : PTm 2 := Syn.subst (Matrix.vecCons (var 0) (pairVectorField 3 (var 1))) term

theorem read_at (p U V x i : PTm n) :
    Γ ⊢[PRAAx] inst2 body i (data p U V x) ≐ ap2 weightF p (weightData (U*i) V x) := by
  simpa [inst2, body, data, term, subst_weightData] using subst_pairVector_eq (Γ := Γ) term i ![p,U,V,x]

def scaledBody : PTm 2 := qmul (fstT (var 1)) (inst2 body (var 0) (sndT (var 1)))

theorem scaled_at (p U V x R i : PTm n) :
    Γ ⊢[PRAAx] inst2 scaledBody i (pairT R (data p U V x)) ≐
      qmul R (ap2 weightF p (weightData (U*i) V x)) := by
  change Γ ⊢[PRAAx] Syn.subst ![i,pairT R (data p U V x)] scaledBody ≐ _
  simp only [scaledBody, GaussianRationalHorner.subst_qmul, subst_inst2, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  exact qmul_congr (fst_pair _ _) ((congrInst2 body (.eqRefl i) (snd_pair _ _)).eqTrans (read_at p U V x i))

private theorem bilateral_compare (f g : PTm 2) (N x y A D : PTm n)
    (hD : Γ ⊢[PRAAx] le one D)
    (center : Γ ⊢[PRAAx] distanceBounded (inst2 f zero x) (inst2 g zero y) A D)
    (positive : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      distanceBounded (inst2 f (succ (var 0)) (Syn.shift x))
        (inst2 g (succ (var 0)) (Syn.shift y)) (Syn.shift A) (Syn.shift D))) :
    Γ ⊢[PRAAx] distanceBounded (bilateral f N x) (bilateral g N y) ((one+two*N)*A) D := by
  have rows := qsum_distance_bounded (shiftBody f) (shiftBody g) N x y A D hD
    (by simpa only [inst2_shiftBody] using positive)
  exact distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _)
    (qsum_distance_add_same hD center (qsum_distance_add_same hD rows rows))

private theorem spatial_at (p h q U V i N x : PTm n)
    (hV : Γ ⊢[PRAAx] le one V) (hi : Γ ⊢[PRAAx] le i N) :
    let a := numerator h U
    let b := denominator h V
    Γ ⊢[PRAAx] distanceBounded (inst2 TwistThetaGaussianIntegerSeam.body i
      (TwistThetaGaussianIntegerSeam.data p (a*a) (b*b))) (inst2 body i (data p U V x))
      (spatialError p h q (U*N) x) (coefficientUnits p h q) := by
  intro a b
  let α := rootNumerator h
  let β := rootDenominator h
  have readWeight : Γ ⊢[PRAAx] weight p i one (a*a) (b*b) ≐
      observation ((α*(U*i))*(α*(U*i))) ((β*V)*(β*V)) p := by
    change Γ ⊢[PRAAx] observation ((a*a)*(i*i)) ((b*b)*(one*one)) p ≐ _
    ipra_congr (observation (var 0) (var 1) (var 2) : PTm 3)
      with [by dsimp only [a, α, numerator]; ipra_ring,
        by dsimp only [b, β, denominator]; ipra_ring, .eqRefl p] using [subst_observation]
  have left := (TwistThetaGaussianIntegerSeam.weight_at (Γ := Γ) p (a*a) (b*b) i).eqTrans readWeight
  have right := read_at (Γ := Γ) p U V x i
  have near := distance_congr left.eqSymm right.eqSymm (.eqRefl _) (.eqRefl _)
    (spatial_coefficient p h q (U*i) V x hV)
  exact distance_radius_mono_same (coefficient_units_positive p h q)
    (spatial_error_monotone p h q (U*i) (U*N) x (mul_le_mul_left U hi)) near

theorem spatial_prefix (p h q U V N x : PTm n) (hV : Γ ⊢[PRAAx] le one V) :
    let a := numerator h U
    let b := denominator h V
    let z := TwistThetaGaussianIntegerSeam.data p (a*a) (b*b)
    Γ ⊢[PRAAx] distanceBounded (bilateral TwistThetaGaussianIntegerSeam.body N z)
      (bilateral body N (data p U V x)) ((one+two*N)*spatialError p h q (U*N) x) (coefficientUnits p h q) := by
  intro a b z
  apply bilateral_compare _ _ _ _ _ _ _ (coefficient_units_positive p h q)
    (spatial_at p h q U V zero N x hV (zero_le N))
  ipra_enter [hi] with [hV] using [z, a, b, subst_data, TwistThetaGaussianIntegerSeam.subst_data,
    subst_numerator, subst_denominator, subst_spatialError, subst_coefficientUnits, Syn.shift, PTm.subst_mul]
  ipra_scope i sh Δ
  exact spatial_at (Γ := Δ) (sh p) (sh h) (sh q) (sh U) (sh V) (succ i) (sh N) (sh x) hV hi

private theorem reciprocal_at (p r h q U V i N x L : PTm n)
    (hU : Γ ⊢[PRAAx] le one U) (hV : Γ ⊢[PRAAx] le one V)
    (range : Γ ⊢[PRAAx] le V (L*U)) (hi : Γ ⊢[PRAAx] le i N) :
    let a := numerator h U
    let b := denominator h V
    let c := a*a
    let d := b*b
    let z := TwistThetaPeriodizedCofinalModels.data p (two*piNumerator q) (piDenominator q) c d (initialReference r c d)
    Γ ⊢[PRAAx] distanceBounded (inst2 TwistThetaPeriodizedCofinalModels.body i z)
      (inst2 scaledBody i (pairT (fraction V U) (data p V U x)))
      (reciprocalError p r h q (V*N) x L) (reciprocalUnits p r h q) := by
  intro a b c d z
  have left := TwistThetaPeriodizedCofinalModels.model_at (Γ := Γ) p (two*piNumerator q)
    (piDenominator q) c d (initialReference r c d) i
  have right := scaled_at (Γ := Γ) p V U x (fraction V U) i
  have near := distance_congr left.eqSymm right.eqSymm (.eqRefl _) (.eqRefl _)
    (normalized_reciprocal_coefficient p r h q U V i x L hU hV range)
  exact distance_radius_mono_same (reciprocal_units_positive p r h q)
    (reciprocal_error_monotone p r h q (V*i) (V*N) x L (mul_le_mul_left V hi)) near

theorem reciprocal_prefix (p r h q U V N x L : PTm n)
    (hU : Γ ⊢[PRAAx] le one U) (hV : Γ ⊢[PRAAx] le one V)
    (range : Γ ⊢[PRAAx] le V (L*U)) :
    let a := numerator h U
    let b := denominator h V
    let c := a*a
    let d := b*b
    let z := TwistThetaPeriodizedCofinalModels.data p (two*piNumerator q) (piDenominator q) c d (initialReference r c d)
    Γ ⊢[PRAAx] distanceBounded (bilateral TwistThetaPeriodizedCofinalModels.body N z)
      (bilateral scaledBody N (pairT (fraction V U) (data p V U x)))
      ((one+two*N)*reciprocalError p r h q (V*N) x L) (reciprocalUnits p r h q) := by
  intro a b c d z
  apply bilateral_compare _ _ _ _ _ _ _ (reciprocal_units_positive p r h q)
    (reciprocal_at p r h q U V zero N x L hU hV range (zero_le N))
  ipra_enter [hi] with [hU, hV, range] using [z, a, b, c, d, subst_data, TwistThetaPeriodizedCofinalModels.subst_data,
    subst_numerator, subst_denominator, subst_initialReference, subst_piNumerator, subst_piDenominator,
    subst_reciprocalError, subst_reciprocalUnits, subst_fraction, Syn.shift, subst_pairT, PTm.subst_mul]
  ipra_scope i sh Δ
  exact reciprocal_at (Γ := Δ) (sh p) (sh r) (sh h) (sh q) (sh U) (sh V) (succ i) (sh N) (sh x) (sh L) hU hV range hi

#print axioms spatial_prefix
#print axioms reciprocal_prefix

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaNamedGaussianBilateral
