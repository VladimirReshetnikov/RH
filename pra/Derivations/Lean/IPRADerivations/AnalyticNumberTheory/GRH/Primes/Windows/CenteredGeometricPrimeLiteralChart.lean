import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.CenteredGeometricPrimeLiteralRows
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderRationalModelProjection

/-! Join the three original literal charges and the finite Euler
comparison at each actual rational finite-difference vertex. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CenteredGeometricPrimeLiteralChart

open_ipra
open LeanProofs.IPRA.Analysis
open CenteredGeometricPrimeLiteralRows (literalModel literal_model_at_ratio)
open CenteredGeometricPrimeModelGuard (scaledNormalizer)
open CenteredGeometricPrimeMoment (Data)
open CenteredGeometricPrimeSource (sourcePos sourceNeg)
open GaussianDominantPairAlgebra (radiusPoint)
open GaussianGammaRealValues (projection)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalHorner (evaluate qmul)
open GaussianRationalMetric (distanceBounded qsub)
open GaussianRationalSyntheticDivision (qmul_congr)
open PrimeRemainderCenteredTransform (transform)
open PrimeRemainderEulerMeanRows (poleAndConstant)
open PrimeRemainderLocalMeshOperands (meshBase meshIncrement)
open PrimeRemainderPhysicalLocalTail (physicalPoint)
open PrimeRemainderHarmonicEntryReadback (mesh)
open PrimeRemainderRationalModelComposition (scaledPrime scaledHarmonic scaledCenter)
open PrimeRemainderRationalModelProjection (model_against_projected_target)
open PrimeRemainderRationalPhysicalEntryFold (physicalNumerator physicalDenominator)
open PrimeRemainderSignedLocalMean (meanFactor)
open SignedGammaComputedMesh (meshPairAt precision)
open SignedGammaWindowSelection.Grid (scalarAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- At the physical vertex, compose the three paid literal terms with
the corrected polynomial through the exact finite Euler transform. -/
theorem literal_vertex_against_projected_chart (data : Data) (x Q l j F C P E₁ E₂ E₃ E₄ D : PTm n)
    (ha : Γ ⊢[PRAAx] le one (scalarAt data.grid.scale x))
    (hS : Γ ⊢[PRAAx] le one (scalarAt data.grid.denominator x))
    (hq : Γ ⊢[PRAAx] le one (scalarAt data.arithmetic.modulus x))
    (hQ : Γ ⊢[PRAAx] le one Q) (hD : Γ ⊢[PRAAx] le one D) :
    let grid := data.grid
    let a := scalarAt grid.scale x
    let S := scalarAt grid.denominator x
    let q := scalarAt data.arithmetic.modulus x
    let r := precision grid data.horizon (sourcePos data) (sourceNeg data) x Q
    let L := RationalHarmonicInterval.horizon (succ S) S (mesh l)
    let p := meshPairAt grid data.horizon (sourcePos data) (sourceNeg data) x Q l
    let U := physicalNumerator grid x Q l L r j
    let V := physicalDenominator grid x Q l L r j
    let z := radiusPoint U V
    let b := meshBase a Q
    let m := meshIncrement a one Q j
    let R := radiusPoint b m
    let B := radiusPoint b (b+m)
    let A := transform (qsub F (poleAndConstant q b m)) C (physicalPoint a one Q j)
    let T := evaluate P (radiusPoint j Q)
    (Γ ⊢[PRAAx] distanceBounded (scaledPrime data x z) (qmul R (qmul B F)) E₁ D) →
    (Γ ⊢[PRAAx] distanceBounded (scaledHarmonic data x z) (qmul (meanFactor q) (qmul R R)) E₂ D) →
    (Γ ⊢[PRAAx] distanceBounded (scaledCenter data x z) (qmul (projection C) R) E₃ D) →
    (Γ ⊢[PRAAx] distanceBounded A T E₄ D) →
    (Γ ⊢[PRAAx] distanceBounded (qmul (scaledNormalizer data x) (literalModel data p j))
      (projection T) (E₁+E₂+E₃+E₄) D) := by
  intro grid a S q r L p U V z b m R B A T prime pole center target
  have ratio := literal_model_at_ratio data x Q l j hS hQ
  have finite := model_against_projected_target data x U V Q j F C T E₁ E₂ E₃ E₄ D
    ha hS hq ratio.andE₁ hQ hD prime pole center target
  exact distance_congr (qmul_congr (.eqRefl _) ratio.andE₂.andE₂.eqSymm)
    (.eqRefl _) (.eqRefl _) (.eqRefl _) finite

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CenteredGeometricPrimeLiteralChart
