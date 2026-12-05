import IPRADerivations.Analysis.Euler.Integration.Incomplete.IntegerValues.GaussianEulerIncompleteFactorialDenominator
import IPRADerivations.Analysis.Euler.HarmonicLogarithms.Algebra.GaussianHarmonicIntegerExponential
import IPRADerivations.Analysis.Euler.HarmonicLogarithms.Algebra.GaussianHarmonicLogarithmPower
import IPRADerivations.Analysis.Gamma.EulerProducts.Exponents.GaussianMeshLogSign

/-! The negative named exponential of the actual geometric slope at
the exact physical center 1/a³ is the original rational ratio S/(S+1). -/

set_option autoImplicit false
set_option maxHeartbeats 670000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SignedGammaNamedGeometricCenter

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianDominantPairAlgebra (radiusPoint radius_congr radius_multiply radius_one)
open GaussianEulerDecayFactorBounds (fraction_is_radius_point)
open GaussianEulerIncompleteFactorialDenominator (radius_rescale)
open GaussianEuclideanDistanceName (pointCN)
open GaussianGammaAdjacentCutoff (multiply_cross)
open GaussianGammaCanonicalExponent (constantF constant_regular)
open GaussianGammaFiniteApproximantName (exponentialInputData exponential_input)
open GaussianGammaReciprocalInverse (constant_inverse)
open GaussianGammaWeierstrassApproximant (constant_data_cross)
open GaussianNameArithmetic (multiplyF multiplyData multiply_fast)
open GaussianNameEquivalence (crossEquivalent cross_refl cross_symm cross_to_diagonal cross_trans)
open GaussianNameRingLaws (multiply_associative multiply_unit_left negativeData negative_equivalent negativeF negative_fast)
open GaussianPositiveRationalLogarithm (logF)
open GaussianRationalHorner (positive_product qmul)
open GaussianRationalReciprocal (qone)
open GaussianRationalNaturalScale (naturalPoint)
open GaussianRationalSyntheticDivision (qmul_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The original positive logarithm reads ((S+1)/S)^M at the exact
integer numerator and denominator powers. -/
def slopeData (S M : PTm n) : PTm n :=
  GaussianPositiveRationalLogarithm.data (pw (succ S) M) (pw S M)

def centerLogF : PR 2 := multiplyF constantF logF
def centerLogData (S M : PTm n) : PTm n :=
  multiplyData constantF logF (radiusPoint one M) (slopeData S M)

def centerExpF : PR 2 := GaussianRadiusExponentialName.nameF (negativeF centerLogF)
def centerExpData (S M : PTm n) : PTm n :=
  exponentialInputData (negativeF centerLogF) (negativeData (centerLogData S M))

private theorem slope_regular (S M : PTm n) (hS : Γ ⊢[PRAAx] le one S) :
    Γ ⊢[PRAAx] pointCN logF (slopeData S M) :=
  GaussianPositiveRationalLogarithm.name_regular _ _
    (.andI (pw_one_le (Common.one_le_succ S) M) (pw_one_le hS M))

private theorem unscale_integer (M : PTm n) (hM : Γ ⊢[PRAAx] le one M) :
    Γ ⊢[PRAAx] qmul (radiusPoint one M) (naturalPoint M) ≐ qone := by
  have m : Γ ⊢[PRAAx] naturalPoint M ≐ radiusPoint M one :=
    fraction_is_radius_point M one (le_refl one)
  exact (qmul_congr (.eqRefl _) m).eqTrans
    ((radius_multiply one M M one hM (le_refl one)).eqTrans
      ((radius_congr (.eqRefl (one*M)) (mul_comm M one)).eqTrans
        ((radius_rescale one one M (le_refl one) hM).eqTrans radius_one)))

/-- The physical reciprocal M cancels the named slope's exact internal
power M. This is an equivalence of the original computed name programs. -/
theorem center_logarithm (S M : PTm n) (hS : Γ ⊢[PRAAx] le one S) (hM : Γ ⊢[PRAAx] le one M) :
    Γ ⊢[PRAAx] crossEquivalent centerLogF logF (centerLogData S M)
      (GaussianPositiveRationalLogarithm.data (succ S) S) := by
  let A := succ S
  let C := radiusPoint one M
  let Y := naturalPoint M
  let X := GaussianPositiveRationalLogarithm.data A S
  let T := GaussianHarmonicIntegerExponential.originalExponentF
  let Z := GaussianHarmonicIntegerExponential.originalExponentData M A S
  let support := GaussianHarmonicIntegerExponential.row_source A S (Common.one_le_succ S) hS
  have hX : Γ ⊢[PRAAx] pointCN logF X := GaussianPositiveRationalLogarithm.name_regular _ _ support.andE₂.andE₁
  have hZ : Γ ⊢[PRAAx] pointCN T Z := GaussianHarmonicIntegerExponential.original_exponent_regular M A S S A support
  have logPower := GaussianHarmonicLogarithmPower.original_logarithm_power A S M support.andE₂.andE₁
  have scaled := GaussianHarmonicIntegerExponential.scaled_to_original_exponent M A S S A support
  have slope : Γ ⊢[PRAAx] crossEquivalent logF T (slopeData S M) Z :=
    cross_trans _ _ _ _ _ _ logPower scaled
  have replace := multiply_cross constantF constantF logF T C C (slopeData S M) Z
    (constant_regular C) (constant_regular C) (slope_regular S M hS) hZ
    (cross_refl _ _ (constant_regular C)) slope
  have assoc := multiply_associative constantF constantF logF C Y X
    (constant_regular C) (constant_regular Y) hX
  have unit := constant_inverse C Y X (unscale_integer M hM)
  have drop := multiply_unit_left (multiplyF constantF constantF) logF
    (multiplyData constantF constantF C Y) X X
    (multiply_fast _ _ _ _ (constant_regular C) (constant_regular Y)) hX unit
  exact cross_trans _ _ _ _ _ _ replace (cross_trans _ _ _ _ _ _ (cross_symm _ _ _ _ assoc) drop)

private theorem ratios_cancel (S : PTm n) (hS : Γ ⊢[PRAAx] le one S) :
    Γ ⊢[PRAAx] qmul (radiusPoint S (succ S)) (radiusPoint (succ S) S) ≐ qone := by
  have hA := Common.one_le_succ (Γ := Γ) S
  exact (radius_multiply S (succ S) (succ S) S hA hS).eqTrans
    ((radius_congr (one_mul (S*succ S)).eqSymm
      ((mul_comm (succ S) S).eqTrans (one_mul (S*succ S)).eqSymm)).eqTrans
        ((radius_rescale one one (S*succ S) (le_refl one) (positive_product S (succ S) hS hA)).eqTrans radius_one))

private theorem negative_log_exponential (S : PTm n) (hS : Γ ⊢[PRAAx] le one S) :
    let R := GaussianPositiveRationalLogarithm.radius (succ S) S
    let X := GaussianPositiveRationalLogarithm.data (succ S) S
    Γ ⊢[PRAAx] crossEquivalent (GaussianRadiusExponentialName.nameF (negativeF logF)) constantF
      (GaussianRadiusExponentialName.data R (negativeData X)) (radiusPoint S (succ S)) := by
  intro R X
  let A := succ S
  let P := GaussianRadiusExponentialName.nameF logF
  let N := GaussianRadiusExponentialName.nameF (negativeF logF)
  let Y := GaussianRadiusExponentialName.data R X
  let Z := GaussianRadiusExponentialName.data R (negativeData X)
  let u := radiusPoint A S
  let v := radiusPoint S A
  have hs : Γ ⊢[PRAAx] GaussianPositiveRationalLogarithm.source A S := .andI (Common.one_le_succ S) hS
  have hi := GaussianPositiveRationalLogarithm.exponential_input A S hs
  have hp : Γ ⊢[PRAAx] pointCN P Y := GaussianRadiusExponentialName.name_regular _ _ _ hi
  have hn : Γ ⊢[PRAAx] pointCN N Z :=
    GaussianRadiusExponentialName.name_regular _ _ _ (GaussianExponentialInverse.negative_input logF R X hi)
  have positive : Γ ⊢[PRAAx] crossEquivalent P constantF Y u :=
    cross_trans _ _ _ _ _ _ (GaussianPositiveRationalLogarithm.exponential_fraction A S hs)
      (constant_data_cross _ _ (fraction_is_radius_point A S hS))
  have replace := multiply_cross constantF P N N u Y Z Z
    (constant_regular u) hp hn hn (cross_symm _ _ _ _ positive) (cross_refl _ _ hn)
  have pair := GaussianExponentialInverse.exponential_inverse logF R X hi
  have product := cross_trans _ _ _ _ _ _ replace
    (cross_trans _ _ _ _ _ _ pair (GaussianNameRingLaws.one_name_cross X u))
  exact GaussianMeshLogSign.cancel_constant N u v Z hn (ratios_cancel S hS) product

/-- The center base read by the exact negative exponential is the
same rational ratio used in the geometric row weights. -/
theorem center_exponential (S M : PTm n) (hS : Γ ⊢[PRAAx] le one S) (hM : Γ ⊢[PRAAx] le one M) :
    Γ ⊢[PRAAx] crossEquivalent centerExpF constantF (centerExpData S M) (radiusPoint S (succ S)) := by
  let X := centerLogData S M
  let Y := GaussianPositiveRationalLogarithm.data (succ S) S
  let R := GaussianPositiveRationalLogarithm.radius (succ S) S
  let Z := negativeData X
  let T := negativeData Y
  let F := negativeF centerLogF
  let G := negativeF logF
  have hf : Γ ⊢[PRAAx] pointCN centerLogF X :=
    multiply_fast _ _ _ _ (constant_regular (radiusPoint one M)) (slope_regular S M hS)
  have sy : Γ ⊢[PRAAx] GaussianPositiveRationalLogarithm.source (succ S) S := .andI (Common.one_le_succ S) hS
  have hg : Γ ⊢[PRAAx] pointCN logF Y := GaussianPositiveRationalLogarithm.name_regular _ _ sy
  have negative := negative_equivalent centerLogF logF X Y hf hg
    (cross_to_diagonal _ _ _ _ (center_logarithm S M hS hM))
  have original := GaussianPositiveRationalLogarithm.exponential_input (succ S) S sy
  have close := GaussianExponentialRadiusIndependence.independent_radii_proper F G (GaussianNameBounds.U F Z) R Z T
    (exponential_input F Z (negative_fast centerLogF X hf))
    (GaussianExponentialInverse.negative_input logF R Y original) negative
  exact cross_trans _ _ _ _ _ _ close (negative_log_exponential S hS)

/-- The original cubic physical center 1/a³ has the exact center base. -/
theorem cubic_center_exponential (S a : PTm n) (hS : Γ ⊢[PRAAx] le one S) (ha : Γ ⊢[PRAAx] le one a) :
    Γ ⊢[PRAAx] crossEquivalent centerExpF constantF (centerExpData S (pw a (num 3)))
      (radiusPoint S (succ S)) :=
  center_exponential S (pw a (num 3)) hS (pw_one_le ha (num 3))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SignedGammaNamedGeometricCenter
