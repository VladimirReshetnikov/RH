import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceClearedVolume
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceSplitPower
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameLoss

/-! # A frame volume bound allowing trace weights in the constraint rows

The square of the section determinant pays both for the ambient
trace form and for one trace factor per constraint block. The
conclusion uses the unweighted product determinant m and carries
N^h on the column index.
-/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 19000

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph.Coordinates

open_ipra
open RationalBlockAlgebraDeterminant (isRatField isBlockAlgMat)
open RationalIntegralBlocks (integerBasis integer_basis_trace)
open RationalStarAlgebraTraceForm (basisTraceGram traceForm isStarAlg)
open RationalSymmetricFactorization (symmetric)
open PairedDiscriminants (magnitude)
open RationalCommonIndex (frameIndex)
open RationalDeterminantPrimeIntegral (integerMatrix)
open RationalIntegralProjection (rank)
open RationalLocalOptimalCarry (transpose_congr_matEq)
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
variable {E a₀ C₀ g h u t F G J C N B Q w L m : PTm n}

theorem trace_frame_estimate (x : Coordinates n) (hn : Γ ⊢[PRAAx] le one N)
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
    let z := x.compose F p h d r
    let Y := x.pulled F p h d r
    let M := x.products Y N h r d
    let a := r+r
    let b := p+h
    let H := blockDiagMat J C p h
    let R := x.system z r r d
    let V := head R a d
    let X := liftImage (x.exchangeWith z p h d) R a b d
    let i := frameIndex B d w
    let j := pw N h * columnIndex B Q d w a
    let D := disc H X b b
    (Γ ⊢[PRAAx] symmetric W d) →
    (Γ ⊢[PRAAx] nonzero (determinant W d)) →
    (Γ ⊢[PRAAx] matEq (metricGram W F d d) W d d) →
    (Γ ⊢[PRAAx] isBlockAlgMat E a₀ u (t+t) h (x.isotropicPair F p h d r)) →
    (Γ ⊢[PRAAx] integerRect Q w a) →
    (Γ ⊢[PRAAx] le (rank B d w) a) →
    (Γ ⊢[PRAAx] matEq (x.isotropicPair F p h d r) (matMul B Q d w a) d a) →
    (Γ ⊢[PRAAx] nonzero (determinant H b)) →
    (Γ ⊢[PRAAx] matEq (metricGram (model J C p h r) (x.chart p h d r) (p+h+(r+r)) d) W d d) →
    (Γ ⊢[PRAAx] nonzero (determinant M (r+h))) →
    (Γ ⊢[PRAAx] integerMatrix M (r+h)) →
    (Γ ⊢[PRAAx] pw L two ≐ pw Δ (g+one)) →
    (Γ ⊢[PRAAx] le (productMinor M t h) (m*pw Δ t)) →
    (Γ ⊢[PRAAx] integerRect V d b ⋏ matEq (matMul R V a d b) (zeroMat a b) a b ⋏
      matEq (matMul (ratInv X b) X b b b) (identityMat b) b b ⋏ le one i ⋏ le one j ⋏
      le (pw (i*j) two * magnitude D) (pw (m*L) two * denominatorOf D)) := by
  intro d p r T W Δ z Y M a b H R V X i j D sym nzW iso ha iq upper columns nh gram prod im scale minor
  have dim : Γ ⊢[PRAAx] u*h ≐ g*h+h+(t*h+t*h) := by ipra_rw [size]; ipra_ring
  have it := integer_basis_trace star ic basis
  have iw := integer_traceForm it ig
  have data := x.product_index dim nzW iso nh gram prod im
  ipra_rcases data as ⟨iv,ker,inv,nz,eq⟩
  have rows := matEq_trans (x.system_pair dim gram nzW iso)
    (matMul_congr_left W a d d (transpose_congr_matEq columns))
  ipra_rcases section_exact ib iq iw upper rows nz as ⟨hi,hj,_,fac⟩
  have split : Γ ⊢[PRAAx] t*h+t*h ≐ (t+t)*h := by ipra_ring
  have gain := section_power_at split field star ic basis pow hh hg ig ib iq ha upper columns sym rows nz
  have cap := trace_minor_bound it ig size small scale gain minor
  have bound := cleared_section_bound (pw_one_le hn h) nz eq fac cap
  exact .andI iv (.andI ker (.andI inv (.andI hi (.andI (Common.one_le_mul _ _ (pw_one_le hn h) hj) bound))))

#print axioms trace_frame_estimate

end LeanProofs.IPRA.Analysis.RationalMetricGraph.Coordinates
