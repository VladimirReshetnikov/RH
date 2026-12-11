import IPRADerivations.Analysis.Gamma.HalfInteger.EulerProducts.GaussianGammaHalfEulerSquare
import IPRADerivations.Analysis.Logarithm.PositiveAxis.GaussianPositiveRationalHalfLogarithm
import IPRADerivations.Analysis.Euler.Integration.Decay.Damping.GaussianEulerWeightedHalfDecay
import IPRADerivations.Analysis.Euler.QuadraticSubstitution.Factors.GaussianEulerSquareFactorInverse
import IPRADerivations.Analysis.Gamma.HalfInteger.GaussianGammaHalfIntegerDomain

/-! At a squared rational Gaussian parameter, the original inverse
coordinate scaling agrees with the literal reciprocal rational. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianFourierSquareScale

open_ipra
open ComplexLogarithmRemainder (oneCode)
open GaussianEulerPositiveScalingConstant (source nameF data inverseF inverseData inverse_regular)
open GaussianGammaAdjacentCutoff (multiply_cross)
open GaussianGammaCanonicalExponent (constantF constant_regular)
open GaussianGammaHalfEulerSquare (cancel_inverse_constant)
open GaussianGammaHalfIntegerDomain (argument)
open GaussianGammaWeierstrassApproximant (constant_data_cross constant_product_cross)
open GaussianNameArithmetic (multiplyF multiplyData)
open GaussianNameEquivalence (crossEquivalent cross_trans cross_symm)
open GaussianNamedBoundedSquareRoot (square_root_cross)
open GaussianPositiveRationalHalfLogarithm (exponentialData exponential_square_root fraction_observations)
open GaussianPositiveRationalLogarithm (fraction)
open GaussianRationalHorner (positive_product ofGaussian)
open GaussianRationalSyntheticDivision (qone)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem square_root_constant (a b : PTm n) (ha : Γ ⊢[PRAAx] le one a) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] crossEquivalent (GaussianRadiusExponentialName.nameF GaussianPositiveRationalHalfLogarithm.nameF) constantF
      (exponentialData (a*a) (b*b)) (fraction a b) := by
  let r := fraction a b
  let s := fraction (a*a) (b*b)
  have hd := positive_product (Γ := Γ) b b hb hb
  have hs : Γ ⊢[PRAAx] GaussianPositiveRationalLogarithm.source (a*a) (b*b) :=
    .andI (positive_product _ _ ha ha) hd
  have product := cross_trans _ _ _ _ _ _ (constant_product_cross (Γ := Γ) r r)
    (constant_data_cross _ _ (GaussianEulerDampedTimeRate.fraction_product a b a b hb hb))
  have literal := square_root_cross constantF constantF r s
    (constant_regular _) (fraction_observations a b hb) (fraction_observations (a*a) (b*b) hd) product
  exact cross_trans _ _ _ _ _ _ (exponential_square_root (a*a) (b*b) hs) (cross_symm _ _ _ _ literal)

private theorem half_argument : Γ ⊢[PRAAx] ofGaussian (argument (zero : PTm n)) two ≐ GaussianEulerSquareFactorInverse.half := by
  have read : Γ ⊢[PRAAx] argument (zero : PTm n) ≐ oneCode := GaussianGammaShiftTrajectory.point_zero oneCode two
  have direct : Γ ⊢[PRAAx] ofGaussian (argument (zero : PTm n)) two ≐ ofGaussian oneCode two := by
    ipra_congr (ofGaussian (var 0) two : PTm 1) with [read]
  have h₂ : Γ ⊢[PRAAx] le one (two : PTm n) := Common.one_le_two
  have goal : Γ ⊢[PRAAx] ofGaussian oneCode two ≐ fraction one two := by
    apply GaussianRationalHorner.canonical_unique _ _ oneCode two
      (GaussianRationalHorner.ofGaussian_canonical _ _ h₂) (GaussianRationalHorner.ofGaussian_canonical _ _ h₂) h₂
      (GaussianRationalHorner.ofGaussian_represents _ _ h₂)
    apply GaussianRationalHorner.represents_congr (.eqRefl _) ?_ (.eqRefl _)
      (GaussianRationalHorner.ofGaussian_represents _ _ h₂)
    apply GaussianRootAlgebra.equal_of_values <;>
      simp only [GaussianRootAlgebra.re_one, GaussianRootAlgebra.im_one,
        GaussianRootAlgebra.re_scale, GaussianRootAlgebra.im_scale] <;> ipra_simps <;> ring
  exact direct.eqTrans goal

private theorem square_scale_name (a b : PTm n) (ha : Γ ⊢[PRAAx] le one a) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] crossEquivalent nameF constantF (data (argument zero) two (a*a) (b*b)) (fraction a b) := by
  let exp := GaussianEulerPositiveScalingConstant.exponentF
  let L := GaussianPositiveRationalLogarithm.logF
  let t := GaussianPositiveRationalLogarithm.data (a*a) (b*b)
  have read : Γ ⊢[PRAAx] GaussianEulerPositiveScalingConstant.exponentData (argument zero) two (a*a) (b*b) ≐
      GaussianNamedHalf.data L t := by
    unfold GaussianEulerPositiveScalingConstant.exponentData GaussianNamedHalf.data
    ipra_congr (multiplyData constantF L (var 0) (var 1) : PTm 2) with [half_argument, .eqRefl t]
  have all : Γ ⊢[PRAAx] data (argument zero) two (a*a) (b*b) ≐ exponentialData (a*a) (b*b) := by
    change Γ ⊢[PRAAx] GaussianRadiusExponentialName.data
      (GaussianNameBounds.U exp (GaussianEulerPositiveScalingConstant.exponentData (argument zero) two (a*a) (b*b)))
      (GaussianEulerPositiveScalingConstant.exponentData (argument zero) two (a*a) (b*b)) ≐
      GaussianRadiusExponentialName.data (GaussianNameBounds.U exp (GaussianNamedHalf.data L t)) (GaussianNamedHalf.data L t)
    ipra_congr (GaussianRadiusExponentialName.data (GaussianNameBounds.U exp (var 0)) (var 0) : PTm 1)
      with [read] using [GaussianNameBounds.subst_U]
  exact GaussianGammaCompactCutoffAlignment.cross_data_congr _ _ _ _ _ _ all.eqSymm (.eqRefl _) (square_root_constant a b ha hb)

theorem inverse_square_at (a b : PTm n) (ha : Γ ⊢[PRAAx] le one a) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] crossEquivalent inverseF constantF (inverseData (argument zero) two (a*a) (b*b)) (fraction b a) := by
  let z := argument (zero : PTm n)
  let c := a*a
  let d := b*b
  let x := inverseData z two c d
  let y := data z two c d
  let r := fraction a b
  let w := fraction b a
  have hs : Γ ⊢[PRAAx] source two c d :=
    .andI Common.one_le_two (.andI (positive_product _ _ ha ha) (positive_product _ _ hb hb))
  have ih := inverse_regular z two c d hs
  have ph := GaussianEulerPositiveScalingConstant.name_regular z two c d hs
  have right := GaussianEulerPositiveScalingConstant.inverse_product z two c d hs
  have lift := multiply_cross nameF constantF inverseF inverseF y r x x ph (constant_regular r) ih ih
    (square_scale_name a b ha hb) (GaussianNameEquivalence.cross_refl _ _ ih)
  have identity := cross_trans _ _ _ _ _ _ (cross_symm _ _ _ _ lift) right
  have atOne : Γ ⊢[PRAAx] crossEquivalent (multiplyF constantF inverseF) GaussianNameRingLaws.oneF
      (multiplyData constantF inverseF r x) w :=
    cross_trans _ _ _ _ _ _ identity (GaussianBoundedInverseApartness.ones_equivalent _ _)
  have reciprocal : Γ ⊢[PRAAx] GaussianRationalHorner.qmul w r ≐ qone :=
    (GaussianRationalSyntheticDivision.qmul_congr (GaussianEulerDecayFactorBounds.fraction_is_radius_point b a ha)
      (GaussianEulerDecayFactorBounds.fraction_is_radius_point a b hb)).eqTrans
      (GaussianEulerWeightedHalfDecay.radius_reciprocal a b ha hb)
  exact cancel_inverse_constant inverseF x w r ih reciprocal atOne

#print axioms inverse_square_at

end LeanProofs.IPRA.Analysis.GaussianFourierSquareScale
