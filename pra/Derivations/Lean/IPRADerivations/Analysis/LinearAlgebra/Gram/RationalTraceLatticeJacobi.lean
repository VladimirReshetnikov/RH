import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceLiftLimit
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalOppositeMinor
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceSourceJacobi
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceListBorder
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceSourceIntegral
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalSharedLastIsometry
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceModelSymmetry
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceBorderDet
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceWeightedFrame

/-! # The reduced determinant on the trace lattice with shared final columns

The leading minor alone determines the numerator on the right.
Symmetry of the trace pairing supplies the opposite minor.
The chart and border equations, integrality of the full product
and the last-coordinate isometry follow from the source data.
The same complementary columns realize the bound on the exchanged
projection in the original joint kernel. Only the pulled columns
need to be integral, allowing rational positive transport. -/

set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 30000

namespace LeanProofs.IPRA.Analysis.RationalIntegralPlane

open_ipra
open GaussianRationalSyntheticBounds (natCode)
open PairedDiscriminants (magnitude)
open PairedDiscriminants.TraceProgram (trace_nonsingular)
open RationalBlockAlgebraDeterminant (isRatField isBlockAlgMat)
open RationalBlockMatrices (hcatMat vcatMat)
open RationalBlockTriangular (zeroMat)
open RationalBorderMetric
open RationalBorderedColumns (tailBlock minorBlock initialIndex)
open RationalCommonIndex (frameIndex)
open RationalDeterminantPrimeIntegral (integerMatrix)
open RationalFrameIndex (removeColumns)
open RationalIntegralBlocks (integerRect integerBasis integer_basis_trace)
open RationalIntegralSplitting (rest)
open RationalMatrixAlgebra
open RationalMetricGraph (unitTop topSection scale_symmetric trace_symmetric scaled_nonzero repeated_border)
open RationalMetricGraph.Coordinates (lastPair listPair sharedTails chart_symmetric traceBorder)
open RationalMetricPairing (inverse_image isometry_nonzero)
open RationalLocalInversion (scaleMat)
open RationalMatrixTraceAndProjectors (metricGram)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalStarAlgebraTraceForm (basisTraceGram basisTraceGram_symmetric traceForm isStarAlg)
open RationalSupMetric (denominatorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {E a C u g s h t A D A' D' j k Y₀ L₁ L₂ V₀ : PTm n}

theorem lattice_jacobi (P₀ : PTm n) {N : PTm n}
    (field : Γ ⊢[PRAAx] isRatField E a h)
    (star : Γ ⊢[PRAAx] isStarAlg E a C h)
    (ic : Γ ⊢[PRAAx] integerMatrix C h) (basis : Γ ⊢[PRAAx] integerBasis E h)
    (pow : Γ ⊢[PRAAx] unitTop E h) (hh : Γ ⊢[PRAAx] le one h)
    (dim : Γ ⊢[PRAAx] u ≐ g+one+(s+s)) (pos : Γ ⊢[PRAAx] le one g)
    (hn : Γ ⊢[PRAAx] le one N)
    (width : Γ ⊢[PRAAx] j+k ≐ s*h) (cols : Γ ⊢[PRAAx] j ≐ t*h)
    (lin : Γ ⊢[PRAAx] isBlockAlgMat E a u u h Y₀)
    (int : Γ ⊢[PRAAx] integerRect (sourceColumns Y₀ (g*h) h (j+k) (u*h)) (u*h) (j+k+h)) :
    let d := u*h
    let r := j+k
    let T := basisTraceGram E C h
    let Δ := magnitude (determinant T h)
    let b := monus g one*h
    let K := traceBorder T N h
    let G := lattice N g s h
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
    let M := magnitude (determinant (minorBlock Z j k h) j)
    let I := frameIndex L d (r+r) * (initialIndex X j k h * initialIndex Z j k h)
    let δ := determinant (reduced J K P V d (h+h) (l*h)) (l*h)
    (Γ ⊢[PRAAx] le one Δ) →
    (Γ ⊢[PRAAx] matEq (metricGram T P₀ h h) (scaleMat (natCode N) T h h) h h) →
    (Γ ⊢[PRAAx] matEq (metricGram J Y₀ d d) J d d) →
    (Γ ⊢[PRAAx] matEq (matMul B (vcatMat (tailBlock A j k) (zeroMat h k) r h k) d (r+h) k)
      (matMul F (vcatMat D (zeroMat h k) r h k) d (r+h) k) d k) →
    (Γ ⊢[PRAAx] matEq (matMul F (vcatMat (tailBlock A' j k) (zeroMat h k) r h k) d (r+h) k)
      (matMul B (vcatMat D' (zeroMat h k) r h k) d (r+h) k) d k) →
    (Γ ⊢[PRAAx] matEq (matMul B (vcatMat L₁ (identityMat h) r h h) d (r+h) h)
      (matMul F (vcatMat L₂ V₀ r h h) d (r+h) h) d h) →
    (Γ ⊢[PRAAx] nonzero (determinant (minorBlock Z j k h) j)) →
    (Γ ⊢[PRAAx] integerRect V d (l*h) ⋏
      matEq (cross J U V d k (l*h)) (zeroMat k (l*h)) k (l*h) ⋏
      matEq (cross J W V d (j+j) (l*h)) (zeroMat (j+j) (l*h)) (j+j) (l*h) ⋏
      matEq (cross J L V d (r+r) (l*h)) (zeroMat (r+r) (l*h)) (r+r) (l*h) ⋏ le one z ⋏
      pw (I*z) two*magnitude δ ≐ pw M two*pw Δ l*denominatorOf δ ⋏
      (le one I ⋏ nonzero δ ⋏ le (pw I two*magnitude δ) (pw M two*pw Δ l*denominatorOf δ)) ⋏
      planeBound P₀ N T g s u h Y₀ V I M) := by
  intro d r T Δ b K G J p l x y F B L S U R P W Y O V z X Z M I δ hd norm iso tail rev last right
  have st := basisTraceGram_symmetric E a C h star
  have it := integer_basis_trace star ic basis
  ipra_rcases lattice_data N field.andE₁.andE₁ pos dim as ⟨hg,ig,unit⟩
  have sj := chart_symmetric (trace_symmetric g st) (scale_symmetric (natCode N) st)
    (lattice_chart pos dim st hn norm)
  have nz := isometry_nonzero (trace_nonsingular it ig hd unit) iso
  have rank : Γ ⊢[PRAAx] g ≐ monus g one+one := (eq_add_of_le pos).eqTrans (add_comm _ _)
  have size : Γ ⊢[PRAAx] g*h ≐ monus g one*h+h := (congrMul rank (.eqRefl h)).eqTrans (by ipra_ring)
  have total : Γ ⊢[PRAAx] u*h ≐ g*h+h+(j+k+(j+k)) := by ipra_rw [dim,width]; ipra_ring
  have fr := inclusion_frame P₀ N size total
  have row := source_frame_rows pos dim width st hn norm
  have other := x.frame_row_transport p iso (inverse_image F (r+h) nz) row
  have left := x.opposite_minor y sj hh width cols it hd row other right
  have im := plane_matrix_integral P₀ pos dim hn width int
  have finalIso := x.frame_last_isometry width fr row iso (inverse_image F (r+h) nz) last
  have gram := x.shared_border hh width cols it st sj fr row tail last im (scaled_nonzero hn hd) finalIso
  ipra_rcases repeated_border N it st as ⟨sk,border⟩
  have hw := pw_one_le (Common.one_le_mul _ _ (pw_one_le hn h) hd) two
  have result := source_jacobi P₀ N field star ic basis pow hh hg ig unit dim size width cols lin nz int
    sk hw right border iso tail rev left right hd sj row gram
  ipra_rcases result as ⟨iv,uv,wv,lv,hz,eq⟩
  have lift := plane_limit width pos dim st hd hn norm nz sk (nonzero_of_abs hw border)
    (M := M) right hz iso iv lv eq
  have bound := RationalJacobi.index_limit right hd hz eq
  exact .andI iv (.andI uv (.andI wv (.andI lv (.andI hz (.andI eq (.andI bound lift))))))

#print axioms lattice_jacobi

end LeanProofs.IPRA.Analysis.RationalIntegralPlane
