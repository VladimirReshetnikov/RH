import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOrdinaryCompactPoisson
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOrdinaryGaussNorm
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaGaussParseval
import IPRADerivations.Analysis.Integration.Moments.Even.GaussianFourierPhasePoint
import IPRADerivations.Analysis.RationalArithmetic.Distances.MetricTactics

/-! One phase clock controls the squared norm of the ordinary odd
Fourier multiplier throughout a finite compact comparison. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOrdinaryGaussClock

open_ipra
open LeanProofs.IPRA.Analysis
open CharacterCyclicRootMultiplication (cyclicProductBudget)
open CharacterRootConjugateComplement (innerProductBudget conjugateBudget)
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open CharacterRootSeparation (separationPrecision separationDenominator)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianEuclideanDistanceName (fraction)
open GaussianFourierPhasePoint (point native point_imaginary)
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalNormSquareTransport (value)
open GaussianRationalSyntheticDivision (qone qmul_congr)
open GaussianRootSchedule (binaryLength binary_length_correct)
open RationalGaussianEmbedding (embed)
open TwistThetaOrdinaryCompactPoisson (energy_of_unit_factor)
open TwistThetaOrdinaryGaussNorm (ordinary_gauss_norm_square)
open TwistThetaOrdinaryGaussRows (gaussSum)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def energyCost (P : PTm n) : PTm n :=
  P*(P*innerProductBudget)+P*cyclicProductBudget*separationDenominator P

ipra_subst energyCost [innerProductBudget, conjugateBudget, cyclicProductBudget, separationDenominator,
  CharacterRootQuarterSeparation.halfTurnDenominator, CharacterRootQuarterFactors.separationFactor,
  CharacterRootComplement.complementProductBudget, CharacterRootWrappedProduct.wrapBudget,
  CharacterRootPhaseCutoffs.productBudget, pw, subst_ap2, PTm.subst_num]

/-- The requested denominator is arbitrary. The clock covers both
the separation of nontrivial phases and the total error numerator. -/
def energyClock (P D : PTm n) : PTm n :=
  phasePrecisionFloor (separationPrecision P + binaryLength (energyCost P*D))

ipra_subst energyClock [TwistThetaGaussParseval.subst_separation_precision,
  GaussianRootSchedule.subst_binaryLength, CharacterRootPhaseCutoffs.subst_phasePrecisionFloor]

def multiplier (negative : Bool) (P p : PTm n) : PTm n :=
  qmul (point negative one one) (gaussSum P p)

ipra_subst multiplier [GaussianFourierPhasePoint.subst_point, TwistThetaOrdinaryGaussRows.subst_gaussSum,
  GaussianRationalHorner.subst_qmul, one]

theorem quarter_turn_energy (negative : Bool) :
    Γ ⊢[PRAAx] value (point negative one one : PTm n) ≐ qone := by
  have im := point_imaginary (Γ := Γ) (n := n) negative one one (le_refl one)
  refine (qmul_congr (.eqRefl _) im).eqTrans ?_
  cases negative <;> simp [point, native, GaussianSineProductImaginaryLogDerivative.axisNumerator] <;>
    ipra_gauss_eq

/-- At any later clock the rotated native Gauss sum has energy
within 1/D of P. Both signs of the imaginary unit work. -/
theorem multiplier_energy (negative : Bool) (P D p : PTm n)
    (hp : Γ ⊢[PRAAx] Primes.prime P) (odd : Γ ⊢[PRAAx] par P ≐ one)
    (hD : Γ ⊢[PRAAx] le one D) (late : Γ ⊢[PRAAx] le (energyClock P D) p) :
    Γ ⊢[PRAAx] distanceBounded (value (multiplier negative P p)) (embed (fraction P one)) one D := by
  let s := separationPrecision P + binaryLength (energyCost P*D)
  have raw := ordinary_gauss_norm_square P p s hp odd (le_add_right _ _) late
  have paid : Γ ⊢[PRAAx] le (energyCost P*D) (unit s) :=
    le_trans (binary_length_correct _).andE₁ (GaussianExponentialReference.unit_monotone (le_add_left _ _))
  have rotated := energy_of_unit_factor _ (gaussSum P p) (quarter_turn_energy (Γ := Γ) negative)
  have close : Γ ⊢[PRAAx] distanceBounded (value (gaussSum P p)) (embed (fraction P one)) one D := by
    ipra_radius_mono raw with [unit_positive s, hD]
    exact le_congr (.eqRefl _) (one_mul _).eqSymm paid
  ipra_dist_congr close with [rotated] using [multiplier]

#print axioms quarter_turn_energy
#print axioms multiplier_energy

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOrdinaryGaussClock
