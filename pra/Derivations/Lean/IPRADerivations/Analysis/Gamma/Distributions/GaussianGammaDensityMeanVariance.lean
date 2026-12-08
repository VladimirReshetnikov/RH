import IPRADerivations.Analysis.Gamma.Distributions.GaussianGammaDensityMomentName
import IPRADerivations.Analysis.Names.Rates.DifferenceQuotients.EndpointRates.GaussianNamedDifferenceQuotientProperness
import IPRADerivations.Analysis.Names.FiniteOperations.Sums.GaussianNamedSumDifference
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianFieldTactics

/-!
# Normalization, mean and variance of the actual Gamma-density moment names

The zero/first/second instances of the literal density-grid moment
program give 1, x and x(x+1). The actual normalized name arithmetic
M2-M1*M1 consequently has value x. Positive real inputs are included;
the source-derived algebra holds throughout the original right half-plane.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianGammaDensityMeanVariance

open_ipra
open GaussianEulerIntegralGammaIdentification (source)
open GaussianGammaRepeatedShift (risingProduct prefix_zero prefix_succ)
open GaussianGammaEulerHeadShift (linear)
open GaussianRationalHorner (qmul qadd ofGaussian)
open GaussianRationalMetric (qsub)
open GaussianRationalSyntheticDivision (qone)
open GaussianGammaCanonicalExponent (constantF constant_regular)
open GaussianNameArithmetic (multiplyF multiplyData multiply_fast)
open GaussianNameEquivalence (crossEquivalent cross_trans)
open GaussianEuclideanDistanceName (pointCN)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "M" => GaussianGammaDensityMomentName.nameF

theorem linear_zero (z B : PTm n) (hB : Γ ⊢[PRAAx] le one B) : Γ ⊢[PRAAx] linear z B zero ≐ ofGaussian z B := by
  ipra_gauss_eq with [GaussianGammaEulerHeadLower.translated_zero z B]

theorem linear_one (z B : PTm n) (hB : Γ ⊢[PRAAx] le one B) : Γ ⊢[PRAAx]
    linear z B one ≐ qadd (ofGaussian z B) qone := by
  ipra_gauss_eq using [GaussianGammaEulerHeadLower.translated]

theorem prefix_one (z B : PTm n) (hB : Γ ⊢[PRAAx] le one B) : Γ ⊢[PRAAx]
    risingProduct z B one ≐ ofGaussian z B := by
  ipra_gauss_eq with [prefix_succ z B zero, prefix_zero z B, linear_zero z B hB]

theorem prefix_two (z B : PTm n) (hB : Γ ⊢[PRAAx] le one B) : Γ ⊢[PRAAx]
    risingProduct z B two ≐ qmul (ofGaussian z B) (qadd (ofGaussian z B) qone) := by
  ipra_gauss_eq with [prefix_succ z B one, prefix_one z B hB, linear_one z B hB]

theorem variance_literal (z B : PTm n) (hB : Γ ⊢[PRAAx] le one B) : Γ ⊢[PRAAx]
    qsub (risingProduct z B two) (qmul (risingProduct z B one) (risingProduct z B one)) ≐ ofGaussian z B := by
  ipra_gauss_eq with [prefix_two z B hB, prefix_one z B hB]

theorem normalization (z R B A : PTm n) (h : Γ ⊢[PRAAx] source z R B A) : Γ ⊢[PRAAx]
    crossEquivalent M constantF (GaussianGammaDensityMomentName.data z R B A zero) qone :=
  cross_trans _ _ _ _ _ _ (GaussianGammaDensityMomentName.original_integer_moment z R B A zero h)
    (GaussianGammaWeierstrassApproximant.constant_data_cross _ _ (prefix_zero z B))
theorem mean (z R B A : PTm n) (h : Γ ⊢[PRAAx] source z R B A) : Γ ⊢[PRAAx]
    crossEquivalent M constantF (GaussianGammaDensityMomentName.data z R B A one) (ofGaussian z B) :=
  cross_trans _ _ _ _ _ _ (GaussianGammaDensityMomentName.original_integer_moment z R B A one h)
    (GaussianGammaWeierstrassApproximant.constant_data_cross _ _ (prefix_one z B h.andE₁.andE₂.andE₁.andE₁))
theorem second_moment (z R B A : PTm n) (h : Γ ⊢[PRAAx] source z R B A) : Γ ⊢[PRAAx]
    crossEquivalent M constantF (GaussianGammaDensityMomentName.data z R B A two)
      (qmul (ofGaussian z B) (qadd (ofGaussian z B) qone)) :=
  cross_trans _ _ _ _ _ _ (GaussianGammaDensityMomentName.original_integer_moment z R B A two h)
    (GaussianGammaWeierstrassApproximant.constant_data_cross _ _ (prefix_two z B h.andE₁.andE₂.andE₁.andE₁))

def varianceF : PR 2 := GaussianNamedDifference.nameF M (multiplyF M M)
def varianceData (z R B A : PTm n) : PTm n := GaussianNamedDifference.data
  (GaussianGammaDensityMomentName.data z R B A two)
  (multiplyData M M (GaussianGammaDensityMomentName.data z R B A one) (GaussianGammaDensityMomentName.data z R B A one))
ipra_subst varianceData

theorem variance_regular (z R B A : PTm n) (h : Γ ⊢[PRAAx] source z R B A) : Γ ⊢[PRAAx]
    pointCN varianceF (varianceData z R B A) :=
  GaussianNamedDifference.name_regular _ _ _ _ (GaussianGammaDensityMomentName.name_regular z R B A two h)
    (multiply_fast _ _ _ _ (GaussianGammaDensityMomentName.name_regular z R B A one h)
      (GaussianGammaDensityMomentName.name_regular z R B A one h))

private theorem constant_difference (x y : PTm n) : Γ ⊢[PRAAx]
    crossEquivalent (GaussianNamedDifference.nameF constantF constantF) constantF (GaussianNamedDifference.data x y) (qsub x y) :=
  GaussianNamedSumDifference.constant_difference x y (qsub x y) (.eqRefl _)

theorem variance (z R B A : PTm n) (h : Γ ⊢[PRAAx] source z R B A) : Γ ⊢[PRAAx]
    crossEquivalent varianceF constantF (varianceData z R B A) (ofGaussian z B) := by
  let x := GaussianGammaDensityMomentName.data z R B A one
  let y := GaussianGammaDensityMomentName.data z R B A two
  let u := risingProduct z B one
  let v := risingProduct z B two
  have hx := GaussianGammaDensityMomentName.name_regular z R B A one h
  have hy := GaussianGammaDensityMomentName.name_regular z R B A two h
  have hu := constant_regular (Γ := Γ) u
  have hv := constant_regular (Γ := Γ) v
  have ex := GaussianGammaDensityMomentName.original_integer_moment z R B A one h
  have ey := GaussianGammaDensityMomentName.original_integer_moment z R B A two h
  have square := GaussianGammaAdjacentCutoff.multiply_cross M constantF M constantF x u x u hx hu hx hu ex ex
  have bound := cross_trans _ _ _ _ _ _ square (GaussianGammaWeierstrassApproximant.constant_product_cross u u)
  have diff := GaussianNamedDifferenceQuotientProperness.difference_proper M constantF (multiplyF M M) constantF y v
    (multiplyData M M x x) (qmul u u) hy hv (multiply_fast _ _ _ _ hx hx) (constant_regular _) ey bound
  exact cross_trans _ _ _ _ _ _ diff (cross_trans _ _ _ _ _ _ (constant_difference v (qmul u u))
    (GaussianGammaWeierstrassApproximant.constant_data_cross _ _ (variance_literal z B h.andE₁.andE₂.andE₁.andE₁)))

theorem actual_original_Gamma_density_mean_variance_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 4
    (source (var 0) (var 1) (var 2) (var 3) ⟶
      crossEquivalent M constantF (GaussianGammaDensityMomentName.data (var 0) (var 1) (var 2) (var 3) one) (ofGaussian (var 0) (var 2)) ⋏
      crossEquivalent varianceF constantF (varianceData (var 0) (var 1) (var 2) (var 3)) (ofGaussian (var 0) (var 2))) :=
  closeUniv 4 (.impI (.andI (mean _ _ _ _ Prf.hyp0) (variance _ _ _ _ Prf.hyp0)))

end LeanProofs.IPRA.Analysis.GaussianGammaDensityMeanVariance
