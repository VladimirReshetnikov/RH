import IPRADerivations.AnalyticNumberTheory.GRH.Euler.Reciprocal.NonrealEulerLocalFactors
import IPRADerivations.AnalyticNumberTheory.GRH.ChangedLevel.Euler.ChangedLevelNamedFactorTable

/-! At zero ordinate the original Euler tables use literal positive
rational weights, with no extra error from the complex phase. -/

set_option autoImplicit false
set_option maxHeartbeats 750000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.NonrealEulerRealFactorReadback

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qmul qzero canonical_unique represents_congr zero_represents ofGaussian_canonical)
open GaussianRationalMetric (qnegative qnegative_canonical)
open GaussianRationalReciprocal (qone)
open GaussianRationalSyntheticDivision (qone_canonical qzero_canonical qmul_congr qmul_zero_right qsub_congr)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianReciprocalHorner (qmul_one_right)
open GaussianRationalFiniteSum (sum_index_congr)
open GaussianRationalPolynomialExponential (scalarBody)
open GaussianGammaCanonicalTailExponential (scalar_zero_point)
open GaussianCoefficientNameBounds (unit)
open GaussianRootAlgebra (equal_of_values re_neg im_neg re_zero im_zero)
open ChangedLevelCharacterSamples (sample)
open NonrealEulerLocalFactors (factor)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem coefficient_zero (den : PTm n) (hDen : Γ ⊢[PRAAx] le one den) :
    Γ ⊢[PRAAx] ComplexPhase.coefficient zero zero den ≐ qzero := by
  let z := ComplexPhase.coefficient zero zero den
  refine canonical_unique z qzero ComplexLogarithmRemainder.zeroCode den
    (qnegative_canonical _) qzero_canonical hDen ?_ (zero_represents den)
  refine represents_congr (.eqRefl _) ?_ (.eqRefl _) (ComplexPhase.coefficient_represents zero zero den hDen)
  change Γ ⊢[PRAAx] GaussianRootAlgebra.equal
    (ComplexLogarithmRemainder.neg ComplexLogarithmRemainder.zeroCode) ComplexLogarithmRemainder.zeroCode
  apply equal_of_values
  · simp only [re_neg,re_zero]
    ring
  · simp only [im_neg,im_zero]
    ring

/-- Zero imaginary displacement evaluates to exactly one at any index
and precision of the actual Dirichlet phase program. -/
theorem zero_ordinate (p N den : PTm n) (hDen : Γ ⊢[PRAAx] le one den) :
    Γ ⊢[PRAAx] ComplexPhase.sample p N zero zero den ≐ qone := by
  let R := ComplexPhase.radius N zero zero den
  let j := GaussianRadiusExponentialName.index R p
  let u := ComplexPhase.logClock (GaussianRadiusExponentialName.inputPrecision R p) N zero zero den
  let z := ComplexPhase.coefficient zero zero den
  have phase : Γ ⊢[PRAAx] GaussianFastValueCut.recode (qmul (ComplexPhase.logSample u N) z) ≐ qzero :=
    (GaussianNameArithmetic.recode_congr
      ((qmul_congr (.eqRefl _) (coefficient_zero den hDen)).eqTrans (qmul_zero_right _))).eqTrans
      (GaussianExponentialReference.recode_fixed _ qzero_canonical)
  exact (ComplexPhase.sample_finite p N zero zero den).eqTrans
    ((sum_index_congr scalarBody (.eqRefl (succ j)) phase).eqTrans (scalar_zero_point j))

/-- The real weight is the existing rootWeight code over its literal
dyadic denominator. This equality keeps the original character clock. -/
theorem real_factor_at (q ordinal c K p d a b den : PTm n) (hDen : Γ ⊢[PRAAx] le one den) :
    Γ ⊢[PRAAx] ChangedLevelEulerFactorName.factor q ordinal c K p d a b zero zero den ≐
      factor (rootWeight K a b d) (unit K) (sample q ordinal c d) := by
  let W := ComplexQuarticVariation.weight K a b d
  let Z := sample q ordinal c d
  have ph : Γ ⊢[PRAAx] ComplexQuarticVariation.weightedPhase K p a b zero zero den d ≐ W :=
    (qmul_congr (.eqRefl _) (zero_ordinate p d den hDen)).eqTrans
      (qmul_one_right W (ofGaussian_canonical _ _ (GaussianCoefficientNameBounds.unit_positive K)))
  exact qsub_congr (.eqRefl _) ((qmul_congr (.eqRefl Z) ph).eqTrans (qmul_commutative Z W))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.NonrealEulerRealFactorReadback
