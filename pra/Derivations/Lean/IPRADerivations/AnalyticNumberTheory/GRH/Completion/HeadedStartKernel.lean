import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderPositiveLaplaceExponentialRepresentative
import IPRADerivations.Analysis.Exponential.Names.Evaluators.GaussianExponentialReference

/-! Read the actual positive kernel sample against one finite exponential
at its own original logarithm query and degree. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeadedStartKernel

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianDominantPairAlgebra (radiusPoint)
open GaussianFastValueCut (exponent)
open GaussianGammaCanonicalExponent (constantF constant_at)
open GaussianNameArithmetic (multiplyModulus multiply_at multiplyRaw recode_congr)
open GaussianNameEquivalence (cross_at)
open GaussianPositiveRationalLogarithm (logF)
open GaussianRationalDistanceOrder (distance_congr distance_two_errors_same)
open GaussianRationalFiniteSum (sum_index_congr)
open GaussianRationalHorner (qmul qmul_canonical)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalPolynomialExponential (scalarBody scalarSum)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRadiusExponentialName (index inputPrecision)
open PrimeRemainderPositiveLaplaceRationalExponential (exponentF exponentData radius)
open PrimeRemainderPositiveLaplaceExponentialRepresentative (sample original_exponential)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The log query actually requested by the finite kernel exponential. -/
def kernelQuery (p a b j w : PTm n) : PTm n :=
  exponent (multiplyModulus constantF logF (radiusPoint j w) (GaussianPositiveRationalLogarithm.data b a))
    (inputPrecision (radius a b j w) p)

/-- The stored kernel is compared with a single finite scalar sum using
the original logarithm of `b/a`, its own degree and its computed query. -/
theorem kernel_against_exponential (p a b j w : PTm n)
    (ha : Γ ⊢[PRAAx] le one a) (hb : Γ ⊢[PRAAx] le one b) (hw : Γ ⊢[PRAAx] le one w) :
    Γ ⊢[PRAAx] distanceBounded (sample p a b j w)
      (scalarSum (qmul (radiusPoint j w) (GaussianPositiveRationalLogarithm.sample (kernelQuery p a b j w) b a))
        (index (radius a b j w) p)) two (unit p) := by
  let R := radius a b j w
  let q := kernelQuery p a b j w
  let c := radiusPoint j w
  let x := exponentData a b j w
  let L := GaussianPositiveRationalLogarithm.data b a
  let z := GaussianPositiveRationalLogarithm.sample q b a
  have e : Γ ⊢[PRAAx] ap2 exponentF (inputPrecision R p) x ≐ qmul c z :=
    (multiply_at constantF logF c L (inputPrecision R p)).eqTrans <|
      (recode_congr (qmul_congr (constant_at q c) (.eqRefl z))).eqTrans
        (GaussianExponentialReference.recode_fixed _ (qmul_canonical _ _))
  have h := distance_two_errors_same (unit_positive p)
    (cross_at _ _ _ _ p p (original_exponential a b j w ha hb hw))
  have read : Γ ⊢[PRAAx] PrimeRemainderPositiveLaplaceRationalExponential.sample p a b j w ≐
      scalarSum (qmul c z) (index R p) :=
    (GaussianRadiusExponentialName.sample_at exponentF R p x).eqTrans
      (sum_index_congr scalarBody (.eqRefl _) e)
  exact distance_congr (.eqRefl _) read (.eqRefl _) (.eqRefl _) h

#print axioms kernel_against_exponential

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeadedStartKernel
