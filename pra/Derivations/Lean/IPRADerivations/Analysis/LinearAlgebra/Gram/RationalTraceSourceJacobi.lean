import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTracePulledIntegral
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceListJacobi
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceSourceField
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceSourceTorsion
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameRowTransport

/-! # Reduced determinant for a standard frame and its pullback

The motion acts on the original space, before removing the common
columns. The first row relation suffices for both frames. The
complementary dimension depends only on the positive rank and the
last line, independently of how the two lists intersect. -/

set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.RationalIntegralPlane

open_ipra
open GaussianRationalL1 (scalarAbs)
open GaussianRationalSyntheticBounds (natCode)
open PairedDiscriminants (magnitude)
open RationalArgmin (rationalEq)
open RationalBlockAlgebraDeterminant (isRatField isBlockAlgMat)
open RationalBlockMatrices (hcatMat vcatMat)
open RationalBlockTriangular (zeroMat)
open RationalBorderMetric
open RationalBorderedColumns (tailBlock minorBlock initialIndex)
open RationalCommonIndex (frameIndex)
open RationalDeterminantPrimeIntegral (integerMatrix)
open RationalFrameIndex (removeColumns projected_selection)
open RationalIntegralBlocks (integerRect integerBasis)
open RationalIntegralSplitting (rest)
open RationalMatrixAlgebra
open RationalMetricGraph (unitTop topSection)
open RationalMetricGraph.Coordinates (lastPair listPair sharedTails)
open RationalMetricPairing (inverse_image)
open RationalMatrixTraceAndProjectors (metricGram)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalStarAlgebraTraceForm (basisTraceGram traceForm isStarAlg)
open RationalSupMetric (denominatorOf)
open RationalSymmetricFactorization (symmetric)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {E a C G u g s h t A D A' D' b H K j k M w Y₀ : PTm n}

theorem source_jacobi (P₀ N : PTm n)
    (field : Γ ⊢[PRAAx] isRatField E a h)
    (star : Γ ⊢[PRAAx] isStarAlg E a C h)
    (ic : Γ ⊢[PRAAx] integerMatrix C h) (basis : Γ ⊢[PRAAx] integerBasis E h)
    (pow : Γ ⊢[PRAAx] unitTop E h) (hh : Γ ⊢[PRAAx] le one h)
    (hg : Γ ⊢[PRAAx] isBlockAlgMat E a u u h G)
    (ig : Γ ⊢[PRAAx] integerMatrix G (u*h))
    (unit : Γ ⊢[PRAAx] magnitude (determinant G (u*h)) ≐ one)
    (dim : Γ ⊢[PRAAx] u ≐ g+one+(s+s)) (pos : Γ ⊢[PRAAx] g*h ≐ b+h)
    (width : Γ ⊢[PRAAx] j+k ≐ s*h) (cols : Γ ⊢[PRAAx] j ≐ t*h)
    (lin : Γ ⊢[PRAAx] isBlockAlgMat E a u u h Y₀)
    (nz : Γ ⊢[PRAAx] nonzero (determinant Y₀ (u*h)))
    (int : Γ ⊢[PRAAx] integerRect (sourceColumns Y₀ (g*h) h (j+k) (u*h)) (u*h) (j+k+h))
    (sk : Γ ⊢[PRAAx] symmetric K (h+h))
    (hw : Γ ⊢[PRAAx] le one w) (hm : Γ ⊢[PRAAx] le one M)
    (border : Γ ⊢[PRAAx] rationalEq (scalarAbs (determinant K (h+h))) (natCode w)) :
    let d := u*h
    let r := j+k
    let T := basisTraceGram E C h
    let Δ := magnitude (determinant T h)
    let J := traceForm T G u h
    let p := g*h
    let l := g+one
    let x := rows (middleChange P₀ N b h) p h r
    let y := x.compose Y₀ p h d r
    let F := inclusions p h r
    let B := sourceColumns Y₀ p h r d
    let L := sourcePair Y₀ p h r d
    let S := sharedTails F B A A' d j k
    let U := RationalFrameIndex.basis S d (k+k)
    let R := RationalFrameIndex.reader S d (k+k)
    let P := lastPair F B d r h
    let W := listPair F B d j k
    let Y := hcatMat U (removeColumns W U R d (j+j) k) d k (j+j)
    let O := pairRows J Y d (k+(j+j))
    let V := rest (jointSection U R O d k (k+(j+j))) (jointRows R O d k (k+(j+j))) d (k+k+(j+j))
    let z := topSection E C G Y O u h (k+(j+j))
    let X := y.products F N h r d
    let Z := x.products B N h r d
    let I := frameIndex L d (r+r) * (initialIndex X j k h * initialIndex Z j k h)
    let δ := determinant (reduced J K P V d (h+h) (l*h)) (l*h)
    (Γ ⊢[PRAAx] matEq (metricGram J Y₀ d d) J d d) →
    (Γ ⊢[PRAAx] matEq (matMul B (vcatMat (tailBlock A j k) (zeroMat h k) r h k) d (r+h) k)
      (matMul F (vcatMat D (zeroMat h k) r h k) d (r+h) k) d k) →
    (Γ ⊢[PRAAx] matEq (matMul F (vcatMat (tailBlock A' j k) (zeroMat h k) r h k) d (r+h) k)
      (matMul B (vcatMat D' (zeroMat h k) r h k) d (r+h) k) d k) →
    (Γ ⊢[PRAAx] nonzero (determinant (minorBlock X j k h) j)) →
    (Γ ⊢[PRAAx] nonzero (determinant (minorBlock Z j k h) j)) →
    (Γ ⊢[PRAAx] le one Δ) → (Γ ⊢[PRAAx] symmetric J d) →
    (Γ ⊢[PRAAx] matEq (matMul H (x.productRows N h r d) (r+h) (r+h) d)
      (pairRows J F d (r+h)) (r+h) d) →
    (Γ ⊢[PRAAx] rationalEq (scalarAbs (determinant (bordered J K W P d (j+j) (h+h)) (j+j+(h+h))))
      (natCode (w*pw M two*pw Δ (t+t)))) →
    (Γ ⊢[PRAAx] integerRect V d (l*h) ⋏
      matEq (cross J U V d k (l*h)) (zeroMat k (l*h)) k (l*h) ⋏
      matEq (cross J W V d (j+j) (l*h)) (zeroMat (j+j) (l*h)) (j+j) (l*h) ⋏
      matEq (cross J L V d (r+r) (l*h)) (zeroMat (r+r) (l*h)) (r+r) (l*h) ⋏ le one z ⋏
      pw (I*z) two*magnitude δ ≐ pw M two*pw Δ l*denominatorOf δ) := by
  intro d r T Δ J p l x y F B L S U R P W Y O V z X Z I δ iso tail rev left right hd sj first gram
  have total : Γ ⊢[PRAAx] u*h ≐ g*h+h+(j+k+(j+k)) := by ipra_rw [dim,width]; ipra_ring
  have size : Γ ⊢[PRAAx] k+k+(j+j)+(g+one)*h ≐ u*h := by ipra_rw [total]; ipra_ring
  have blocks : Γ ⊢[PRAAx] j+k+(j+k) ≐ (s+s)*h := by ipra_rw [width]; ipra_ring
  have front := inclusion_frame P₀ N pos total
  have map := inverse_image F (r+h) nz
  have back := x.frame_compose front map
  have second := x.frame_row_transport p iso map first
  have il := pair_of_pulled total int
  have hl := source_pair_field dim width field.andE₁ lin nz
  ipra_rcases standard_section total as ⟨ih,inv⟩
  exact x.list_jacobi y N field star ic basis pow hh hg ig unit size cols blocks sk hw hm border
    front back tail rev ih inv il hl left right hd sj first second gram

#print axioms source_jacobi

end LeanProofs.IPRA.Analysis.RationalIntegralPlane
