import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceWeightedColumns
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceWeightedInvertible
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceWeightedProduct
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceFrameAllowance

/-! # Bound the weighted lift by the minor of the original chart -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 19000

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph.Coordinates

open_ipra
open RationalLocalInversion (scaleMat)
open GaussianRationalSyntheticBounds (natCode)
open RationalBlockAlgebraDeterminant (isRatField isBlockAlgMat)
open RationalIntegralBlocks (integerBasis integer_basis_trace)
open RationalStarAlgebraTraceForm (basisTraceGram traceForm isStarAlg)
open RationalSymmetricFactorization (symmetric)
open PairedDiscriminants (magnitude)
open RationalCommonIndex (frameIndex)
open RationalDeterminantPrimeIntegral (integerMatrix)
open RationalIntegralProjection (rank)
open RationalSupMetric (denominatorOf)
open PairedDiscriminants.TracePair (productMinor)
open RationalBlockMatrices (blockDiagMat)
open RationalBlockTriangular (zeroMat)
open RationalGramFactors (disc)
open RationalIntegralBlocks (integerRect)
open RationalIntegralSplitting (head)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram)
open RationalPositiveDefiniteInverse (ratInv)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {E a₀ C₀ g h u t F G J C N B Q w L : PTm n}

theorem weighted_frame_estimate (y : Coordinates n) (hn : Γ ⊢[PRAAx] le one N)
    (size : Γ ⊢[PRAAx] u ≐ g+one+(t+t))
    (field : Γ ⊢[PRAAx] isRatField E a₀ h)
    (star : Γ ⊢[PRAAx] isStarAlg E a₀ C₀ h)
    (ic : Γ ⊢[PRAAx] integerMatrix C₀ h) (basis : Γ ⊢[PRAAx] integerBasis E h)
    (pow : Γ ⊢[PRAAx] unitTop E h) (hh : Γ ⊢[PRAAx] le one h)
    (hg : Γ ⊢[PRAAx] isBlockAlgMat E a₀ u u h G)
    (ig : Γ ⊢[PRAAx] integerMatrix G (u*h))
    (small : Γ ⊢[PRAAx] le (magnitude (determinant G (u*h))) one)
    (ib : Γ ⊢[PRAAx] integerRect B (u*h) w) :
    let d := u*h
    let p := g*h
    let r := t*h
    let T := basisTraceGram E C₀ h
    let W := traceForm T G u h
    let Δ := magnitude (determinant T h)
    let x := y.weighted T t h d
    let Z := y.pulled F p h d r
    let m := productMinor (y.products Z N h r d) t h
    let z := x.compose F p h d r
    let M := y.products Z N h r d
    let a := r+r
    let b := p+h
    let H := blockDiagMat J C p h
    let R := x.system z r r d
    let V := head R a d
    let X := liftImage (x.exchangeWith z p h d) R a b d
    let i := frameIndex B d w
    let j := pw N h * columnIndex B Q d w a
    let D := disc H X b b
    (Γ ⊢[PRAAx] nonzero (determinant T h)) →
    (Γ ⊢[PRAAx] symmetric W d) →
    (Γ ⊢[PRAAx] nonzero (determinant W d)) →
    (Γ ⊢[PRAAx] matEq (metricGram W F d d) W d d) →
    (Γ ⊢[PRAAx] y.linear E a₀ g t u h) →
    (Γ ⊢[PRAAx] isBlockAlgMat E a₀ u u h F) →
    (Γ ⊢[PRAAx] integerRect Q w a) →
    (Γ ⊢[PRAAx] le (rank B d w) a) →
    (Γ ⊢[PRAAx] matEq (y.isotropicPair F p h d r) (matMul B Q d w a) d a) →
    (Γ ⊢[PRAAx] nonzero (determinant H b)) →
    (Γ ⊢[PRAAx] matEq (metricGram (model J C p h r) (x.chart p h d r) (p+h+(r+r)) d) W d d) →
    (Γ ⊢[PRAAx] nonzero (determinant M (r+h))) →
    (Γ ⊢[PRAAx] integerRect (matMul y.constraint Z r d (r+h)) r (r+h)) →
    (Γ ⊢[PRAAx] integerRect (scaleMat (natCode N) (matMul y.negPart Z h d (r+h)) h (r+h)) h (r+h)) →
    (Γ ⊢[PRAAx] pw L two ≐ pw Δ (g+one)) →
    (Γ ⊢[PRAAx] integerRect V d b ⋏ matEq (matMul R V a d b) (zeroMat a b) a b ⋏
      matEq (matMul (ratInv X b) X b b b) (identityMat b) b b ⋏ le one i ⋏ le one j ⋏
      le (pw (i*j) two * magnitude D) (pw (m*L) two * denominatorOf D)) := by
  intro d p r T W Δ x Z m z M a b H R V X i j D nt sym nzW iso lin hf iq upper columns nh gram prod top bot scale
  have dim : Γ ⊢[PRAAx] u*h ≐ g*h+h+(t*h+t*h) := by ipra_rw [size]; ipra_ring
  have it := integer_basis_trace star ic basis
  have nz := x.chart_nonzero dim gram nzW
  have both := matEq_trans (y.weighted_pair F dim nz) columns
  have inv := y.weighted_invertible F dim nt nz prod
  have ha := y.weighted_columns size star.andE₁ lin hf (RationalMetricPairing.isometry_nonzero nzW iso) nz
  ipra_rcases y.weighted_product F dim it nz top bot as ⟨im,minor⟩
  exact x.trace_frame_estimate hn size field star ic basis pow hh hg ig small ib sym nzW iso ha
    iq upper both nh gram inv im scale (le_congr (.eqRefl _) minor (le_refl _))

#print axioms weighted_frame_estimate

end LeanProofs.IPRA.Analysis.RationalMetricGraph.Coordinates
