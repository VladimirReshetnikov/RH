import IPRADerivations.Analysis.RationalArithmetic.Embeddings.GaussianNaturalFraction
import IPRADerivations.Analysis.Geometry.GeometricBounds.GaussianGeometricMoments
import IPRADerivations.Analysis.Geometry.GeometricBounds.GaussianNaturalPowerSeries
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.CenteredGeometricPrimeModelGuard
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderVariableFiniteTransform
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderZerothCenteredReadback

/-! Assemble the original centered physical row from its prime, pole,
and center contributions at the same rational node. -/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderRationalModelComposition

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianGeometricMoments (constant_power_series inverseMass linear_power_series linearSum)
open GaussianNaturalPowerSeries (powerSeries)
open LeanProofs.IPRA.Analysis.Products (fact)
open CenteredGeometricPrimeMoment (Data hData)
open CenteredGeometricPrimeModel (normalizedModel primeComponent prime_component_on_common_mass)
open CenteredGeometricPrimeModelGuard (model_at_physical_scale physicalScale scaledNormalizer)
open CenteredGeometricPrimeSource (sourcePos sourceNeg)
open GaussianDominantPairAlgebra (radiusPoint)
open GaussianEulerBetaPrimitivePascal (right_product_difference)
open GaussianNameArithmetic (product_distance sum_difference)
open GaussianNamedDifference (difference_distance)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalFiniteGeometric (geometricSum)
open GaussianRationalHorner (qadd qmul)
open GaussianRationalInvertibleNorm (qmul_roundtrip)
open GaussianRationalMetric (bounded distanceBounded qsub)
open GaussianRationalRoundedPower (multiplication_difference)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr qsub_congr reverse_difference)
open GaussianNaturalFraction (radius_reciprocal)
open GaussianReciprocalHorner (qmul_associative)
open PrimeRemainderCenteredTransform (transform)
open PrimeRemainderEulerMeanRows (poleAndConstant)
open PrimeRemainderLocalMeshOperands (meshBase meshIncrement)
open PrimeRemainderPhysicalLocalTail (physicalPoint)
open PrimeRemainderRationalFold (normalizedSeries)
open PrimeRemainderSignedLocalMean (meanFactor)
open PrimeRemainderVariableFiniteTransform (transform_readback)
open PrimeRemainderZerothCenteredReadback (centerSample slopeSample)
open SignedGammaGeometricRowPayment (modelValue)
open SignedGammaWindowSelection.Grid (scalarAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def scaledPrime (data : Data) (x z : PTm n) : PTm n := qmul (physicalScale data x) (primeComponent data x z)
def scaledHarmonic (data : Data) (x z : PTm n) : PTm n :=
  qmul (physicalScale data x) (qmul (slopeSample data x) (linearSum z (scalarAt data.horizon x)))
def scaledCenter (data : Data) (x z : PTm n) : PTm n :=
  qmul (physicalScale data x) (qmul (centerSample data x) (geometricSum z (scalarAt data.horizon x)))

/-- The exact original physically scaled model is the original prime
component minus the exact harmonic and signed stored-center charges. -/
theorem scaled_model_charges_readback (data : Data) (x z : PTm n)
    (ha : Γ ⊢[PRAAx] le one (scalarAt data.grid.scale x))
    (hS : Γ ⊢[PRAAx] le one (scalarAt data.grid.denominator x))
    (hq : Γ ⊢[PRAAx] le one (scalarAt data.arithmetic.modulus x)) :
    Γ ⊢[PRAAx] qmul (scaledNormalizer data x)
      (modelValue data.grid data.horizon (sourcePos data) (sourceNeg data) x z) ≐
      qsub (qsub (scaledPrime data x z) (scaledHarmonic data x z)) (scaledCenter data x z) := by
  let N := scalarAt data.horizon x
  let F := fact (scalarAt data.arithmetic.horizon x)
  let S := physicalScale data x
  let P := primeComponent data x z
  let J := slopeSample data x
  let Cp := radiusPoint (scalarAt data.centerPos x) F
  let Cn := radiusPoint (scalarAt data.centerNeg x) F
  let V := powerSeries (var 0 : PTm 2) N x z
  let W := powerSeries (one : PTm 2) N x z
  let C := centerSample data x
  let L := qmul J (linearSum z N)
  let B := qmul C (geometricSum z N)
  let M := normalizedModel data x z
  have flat : Γ ⊢[PRAAx] M ≐ qadd (qsub P (qmul J V)) (qsub (qmul Cn W) (qmul Cp W)) :=
    sum_difference P (qmul J V) (qmul Cn W) (qmul Cp W)
  have center : Γ ⊢[PRAAx] qsub (qmul Cp W) (qmul Cn W) ≐ B :=
    (right_product_difference Cp Cn W).eqSymm.eqTrans (qmul_congr (.eqRefl C) (constant_power_series z N x))
  have neg : Γ ⊢[PRAAx] GaussianRationalMetric.qnegative (qsub (qmul Cp W) (qmul Cn W)) ≐
      GaussianRationalMetric.qnegative B := GaussianInverseBinomialRows.negative_congr center
  have split : Γ ⊢[PRAAx] M ≐ qsub (qsub P L) B :=
    flat.eqTrans (qadd_congr (qsub_congr (.eqRefl P) (qmul_congr (.eqRefl J) (linear_power_series z N x)))
      ((reverse_difference (qmul Cp W) (qmul Cn W)).eqTrans neg))
  exact (model_at_physical_scale data x z ha hS hq).eqTrans ((qmul_congr (.eqRefl S) split).eqTrans
    ((multiplication_difference S (qsub P L) B).eqSymm.eqTrans
      (qsub_congr (multiplication_difference S P L).eqSymm (.eqRefl _))))

/-- Convert the node-gap-normalized prime estimate into the original
physically scaled prime contribution using the exact inverse mass. -/
theorem scaled_prime_against_mean (data : Data) (U V : PTm 1) (x B F R E G M D : PTm n)
    (hv : Γ ⊢[PRAAx] le one (scalarAt V x))
    (huv : Γ ⊢[PRAAx] lt (scalarAt U x) (scalarAt V x))
    (hD : Γ ⊢[PRAAx] le one D) :
    let a := scalarAt data.grid.scale x
    let S := scalarAt data.grid.denominator x
    let z := radiusPoint (scalarAt U x) (scalarAt V x)
    let A := pw a (num 3)
    let N := scalarAt (PrimeRemainderGeometricHinge.lastCutoff data.grid data.horizon) x
    let K := fact N*fact (scalarAt data.arithmetic.horizon x)
    let Y := inverseMass A S (scalarAt U x) (scalarAt V x)
    (Γ ⊢[PRAAx] bounded Y A one) →
    (Γ ⊢[PRAAx] bounded (qmul B F) M one) →
    (Γ ⊢[PRAAx] distanceBounded Y R G D) →
    (Γ ⊢[PRAAx] distanceBounded (qmul (radiusPoint one K)
      (normalizedSeries data.grid data.horizon U V (hData data) x)) (qmul B F) E D) →
    (Γ ⊢[PRAAx] distanceBounded (scaledPrime data x z) (qmul R (qmul B F)) (E*A+M*G) D) := by
  intro a S z A N K Y hY hBF mass prime
  let u := scalarAt U x
  let v := scalarAt V x
  let g := monus v u
  let I := radiusPoint v g
  let Q := radiusPoint g v
  let P := primeComponent data x z
  let T := qmul (radiusPoint one K) (normalizedSeries data.grid data.horizon U V (hData data) x)
  let W := physicalScale data x
  have hg : Γ ⊢[PRAAx] le one g := Common.one_le_monus_of_lt u v huv
  have eq : Γ ⊢[PRAAx] qmul Q P ≐ T := prime_component_on_common_mass data U V x
  have left : Γ ⊢[PRAAx] qmul T Y ≐ scaledPrime data x z := by
    have inverse : Γ ⊢[PRAAx] qmul I Q ≐ GaussianRationalReciprocal.qone := radius_reciprocal g v hg hv
    have e := qmul_roundtrip I Q P inverse (GaussianRationalHorner.qmul_canonical _ _)
    exact (GaussianRationalPowerAlgebra.qmul_commutative T Y).eqTrans
      ((qmul_congr (.eqRefl Y) eq.eqSymm).eqTrans ((qmul_associative W I (qmul Q P)).eqTrans
        (qmul_congr (.eqRefl W) e)))
  exact distance_congr left (GaussianRationalPowerAlgebra.qmul_commutative (qmul B F) R) (.eqRefl _) (.eqRefl D)
    (product_distance T (qmul B F) Y R E G D A M hD prime mass hY hBF)

/-- When the three actual normalized row components approximate their
finite Euler targets at one radius, they approximate the actual centered transform. -/
theorem model_against_finite_transform (data : Data) (x z Q j F C E₁ E₂ E₃ D : PTm n)
    (ha : Γ ⊢[PRAAx] le one (scalarAt data.grid.scale x))
    (hS : Γ ⊢[PRAAx] le one (scalarAt data.grid.denominator x))
    (hq : Γ ⊢[PRAAx] le one (scalarAt data.arithmetic.modulus x))
    (hQ : Γ ⊢[PRAAx] le one Q) (hD : Γ ⊢[PRAAx] le one D) :
    let a := scalarAt data.grid.scale x
    let q := scalarAt data.arithmetic.modulus x
    let b := meshBase a Q
    let m := meshIncrement a one Q j
    let R := radiusPoint b m
    let B := radiusPoint b (b+m)
    (Γ ⊢[PRAAx] distanceBounded (scaledPrime data x z) (qmul R (qmul B F)) E₁ D) →
    (Γ ⊢[PRAAx] distanceBounded (scaledHarmonic data x z) (qmul (meanFactor q) (qmul R R)) E₂ D) →
    (Γ ⊢[PRAAx] distanceBounded (scaledCenter data x z) (qmul C R) E₃ D) →
    (Γ ⊢[PRAAx] distanceBounded (qmul (scaledNormalizer data x)
      (modelValue data.grid data.horizon (sourcePos data) (sourceNeg data) x z))
      (transform (qsub F (poleAndConstant q b m)) C (physicalPoint a one Q j)) (E₁+E₂+E₃) D) := by
  intro a q b m R B prime pole center
  have first := difference_distance _ _ _ _ E₁ E₂ D hD prime pole
  have near := difference_distance _ _ _ _ (E₁+E₂) E₃ D hD first center
  exact distance_congr (scaled_model_charges_readback data x z ha hS hq).eqSymm
    (transform_readback q a one Q j F C ha (le_refl one) hQ).eqSymm (.eqRefl _) (.eqRefl _) near

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderRationalModelComposition
