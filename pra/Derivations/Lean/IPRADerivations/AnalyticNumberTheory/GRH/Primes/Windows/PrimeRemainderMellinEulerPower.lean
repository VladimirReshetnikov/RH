import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderMellinFiniteDirichlet
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.CharacterSamples.RawCharacterWeightedPhaseAgreement
import IPRADerivations.Analysis.Beta.Endpoints.Upper.GaussianBetaUpperPowerCancellation

/-! The original pure complex power in the Mellin Dirichlet atom
is the original weighted Euler phase at the same complex parameter. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderMellinEulerPower

open_ipra
open LeanProofs.IPRA.Analysis
open ComplexLogarithmRemainder (add scale)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianDominantPairAlgebra (radiusNumerator radius_represents)
open GaussianEulerIntegrandName (coefficient powerExponentF powerExponentData powerRadius powerF powerData power_input)
open GaussianEulerPowerIncrement (point)
open GaussianGammaCanonicalExponent (constantF constant_regular)
open GaussianGammaEulerHeadShift (shifted)
open GaussianGammaFiniteApproximantName (logF logExponentF logExponentData exponential_input)
open GaussianNameEquivalence (crossEquivalent cross_symm cross_trans cross_diagonal_at)
open GaussianNameArithmetic (multiplyF multiplyData)
open GaussianRationalHorner (ofGaussian canonical_unique ofGaussian_canonical ofGaussian_represents
  represents_congr positive_product)
open GaussianRationalMetric (distanceBounded qnegative)
open GaussianRationalDistanceOrder (distance_triangle_same)
open RawCharacterWeightedPhaseAgreement (coordinate rowCost weighted_phase_against_anchor)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Common native numerator for s=a/b+i(u−v)/den. -/
def spectralNumerator (a b u v den : PTm n) : PTm n :=
  add (scale den (radiusNumerator a)) (scale b (ComplexPhase.numerator u v))
ipra_subst spectralNumerator

theorem coordinate_at_common_denominator (a b u v den : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (hd : Γ ⊢[PRAAx] le one den) :
    Γ ⊢[PRAAx] coordinate a b u v den ≐ ofGaussian (spectralNumerator a b u v den) (b*den) := by
  let A := radiusNumerator a
  let C := ComplexPhase.numerator u v
  let D := b*den
  let x := RawCharacterNamedRationalPower.weightCoordinate a b
  let y := RawCharacterWeightedPhaseAgreement.ordinate u v den
  have hD : Γ ⊢[PRAAx] le one D := positive_product _ _ hb hd
  have l := GaussianRationalSyntheticDivision.rescale_to x A b den D (radius_represents a b hb) (.eqRefl _)
  have r := GaussianRationalSyntheticDivision.rescale_to y C den b D (ofGaussian_represents _ _ hd) (mul_comm _ _)
  exact canonical_unique _ _ _ _ (GaussianRationalHorner.qadd_canonical x y) (ofGaussian_canonical _ _ hD) hD
    (GaussianRationalHorner.qadd_represents _ _ _ _ _ hD l r) (ofGaussian_represents _ _ hD)

private theorem negated_fraction (z B : PTm n) (hB : Γ ⊢[PRAAx] le one B) :
    Γ ⊢[PRAAx] ofGaussian (ComplexLogarithmRemainder.neg z) B ≐ qnegative (ofGaussian z B) :=
  canonical_unique _ _ _ _ (ofGaussian_canonical _ _ hB) (GaussianRationalMetric.qnegative_canonical _) hB
    (ofGaussian_represents _ _ hB) (GaussianRationalMetric.qnegative_represents _ _ _ (ofGaussian_represents z B hB))

/-- The shifted coefficient of the Mellin primitive is exactly −s. -/
theorem mellin_power_exponent (z B : PTm n) (hB : Γ ⊢[PRAAx] le one B) :
    Γ ⊢[PRAAx] coefficient (shifted (ComplexLogarithmRemainder.neg z) B) B ≐ qnegative (ofGaussian z B) :=
  (GaussianEulerIntegrationByPartsParameterShift.shifted_coefficient (ComplexLogarithmRemainder.neg z) B hB).eqTrans
    ((GaussianRationalLinearProduct.qadd_commutative _ _).eqTrans
      ((GaussianEulerIntegrationByPartsLinear.coefficient_plus_one (ComplexLogarithmRemainder.neg z) B hB).eqTrans (negated_fraction z B hB)))

/-- The named original Mellin power uses the same integer logarithm and
complex exponent as the original character evaluator. -/
theorem original_named_power (N z B : PTm n) (hN : Γ ⊢[PRAAx] le one N) (hB : Γ ⊢[PRAAx] le one B) :
    Γ ⊢[PRAAx] crossEquivalent RawCharacterNamedAnchorExponential.nameF powerF
      (RawCharacterNamedAnchorExponential.data N (ofGaussian z B)) (powerData (shifted (ComplexLogarithmRemainder.neg z) B) B N one) := by
  let K := GaussianPositiveRationalLogarithm.logF
  let l := GaussianPositiveRationalLogarithm.data N one
  let C := qnegative (ofGaussian z B)
  let V := coefficient (shifted (ComplexLogarithmRemainder.neg z) B) B
  let x := logExponentData z B N
  let y := powerExponentData (shifted (ComplexLogarithmRemainder.neg z) B) B N one
  let R := GaussianNameBounds.U logExponentF x
  let U := powerRadius (shifted (ComplexLogarithmRemainder.neg z) B) B N one
  have hL := GaussianGammaFiniteApproximantName.log_regular N hN
  have hK := GaussianPositiveRationalLogarithm.name_regular N one (.andI hN (le_refl one))
  have hC := constant_regular (Γ := Γ) C
  have hV := constant_regular (Γ := Γ) V
  have w := GaussianNameRingLaws.multiply_commutative logF constantF N C hL hC
  have log := cross_symm _ _ _ _ (GaussianBetaUpperPowerCancellation.rational_log_integer N hN)
  have coeff := GaussianGammaWeierstrassApproximant.constant_data_cross _ _
    (mellin_power_exponent z B hB).eqSymm
  have product := GaussianGammaAdjacentCutoff.multiply_cross constantF constantF logF K C V N l hC hV hL hK coeff log
  have align := GaussianExponentialRadiusIndependence.independent_radii_proper logExponentF powerExponentF R U x y
    (exponential_input _ _ (GaussianGammaFiniteApproximantName.log_exponent_regular z B N hN))
    (power_input (shifted (ComplexLogarithmRemainder.neg z) B) B N one (.andI hB (.andI hN (le_refl _))))
    (cross_trans _ _ _ _ _ _ w product)
  exact cross_trans _ _ _ _ _ _ (RawCharacterNamedAnchorExponential.exponential_literal_cross N z B hN) align

/-- At actual original harmonic and root clocks, the separately
computed weighted character phase agrees with the literal Mellin power. -/
theorem actual_weighted_phase (p K N a b u v den : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hb : Γ ⊢[PRAAx] le one b) (hd : Γ ⊢[PRAAx] le one den)
    (paid : Γ ⊢[PRAAx] le (RawCharacterRealWeightAgreement.rawClock p b) K) :
    Γ ⊢[PRAAx] distanceBounded (ComplexQuarticVariation.weightedPhase K p a b u v den N)
      (point p (shifted (ComplexLogarithmRemainder.neg (spectralNumerator a b u v den)) (b*den)) (b*den) N one)
      (rowCost N a b u v den+two) (unit p) := by
  let z := spectralNumerator a b u v den
  let B := b*den
  let c := coordinate a b u v den
  let X := RawCharacterNamedAnchorExponential.data N c
  let Y := RawCharacterNamedAnchorExponential.data N (ofGaussian z B)
  have can : Γ ⊢[PRAAx] GaussianRationalHorner.canonical c :=
    GaussianRationalHorner.qadd_canonical _ _
  have factor := RawCharacterNamedAnchorExponential.anchor_factorization N zero c hN can
  have compatible : Γ ⊢[PRAAx] X ≐ Y := by
    ipra_congr (RawCharacterNamedAnchorExponential.data (var 0) (var 1) : PTm 2) with
      [.eqRefl N,coordinate_at_common_denominator a b u v den hb hd]
  have named := GaussianNameEquivalence.cross_data_congr _ _ _ _ _ _ compatible.eqSymm (.eqRefl _)
      (original_named_power N z B hN (positive_product _ _ hb hd))
  have bridge := cross_trans _ _ _ _ _ _ (cross_symm _ _ _ _ factor) named
  exact distance_triangle_same _ _ _ _ _ _ (unit_positive p)
    (weighted_phase_against_anchor p K N zero a b u v den hN hb paid) (cross_diagonal_at p bridge)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderMellinEulerPower
