import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalRetractedPairing
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceJacobi
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalSharedListRows

/-! # The retracted trace determinant for two lists with common tails

Use the complete signed lists for field linearity. Their lattice index
and the two initial row indices enter the determinant multiplicatively.
The rational changes of generators are computed from the two frames. -/

set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph.Coordinates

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
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalStarAlgebraTraceForm (basisTraceGram traceForm isStarAlg)
open RationalSupMetric (denominatorOf)
open RationalSymmetricFactorization (symmetric)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {E a C G u v h t l F B A D A' D' H p D₁ D₂ K j k M w : PTm n}

theorem list_jacobi (x y : Coordinates n) (N : PTm n)
    (field : Γ ⊢[PRAAx] isRatField E a h)
    (star : Γ ⊢[PRAAx] isStarAlg E a C h)
    (ic : Γ ⊢[PRAAx] integerMatrix C h) (basis : Γ ⊢[PRAAx] integerBasis E h)
    (pow : Γ ⊢[PRAAx] unitTop E h) (hh : Γ ⊢[PRAAx] le one h)
    (hg : Γ ⊢[PRAAx] isBlockAlgMat E a u u h G)
    (ig : Γ ⊢[PRAAx] integerMatrix G (u*h))
    (unit : Γ ⊢[PRAAx] magnitude (determinant G (u*h)) ≐ one)
    (size : Γ ⊢[PRAAx] k+k+(j+j)+l*h ≐ u*h) (cols : Γ ⊢[PRAAx] j ≐ t*h)
    (width : Γ ⊢[PRAAx] j+k+(j+k) ≐ v*h)
    (sk : Γ ⊢[PRAAx] symmetric K (h+h))
    (hw : Γ ⊢[PRAAx] le one w) (hm : Γ ⊢[PRAAx] le one M)
    (border : Γ ⊢[PRAAx] rationalEq (scalarAbs (determinant K (h+h))) (natCode w)) :
    let d := u*h
    let r := j+k
    let T := basisTraceGram E C h
    let Δ := magnitude (determinant T h)
    let J := traceForm T G u h
    let L := signedLists F B d r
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
    (Γ ⊢[PRAAx] x.frame F p h r d) → (Γ ⊢[PRAAx] y.frame B p h r d) →
    (Γ ⊢[PRAAx] matEq (matMul B (vcatMat (tailBlock A j k) (zeroMat h k) r h k) d (r+h) k)
      (matMul F (vcatMat D (zeroMat h k) r h k) d (r+h) k) d k) →
    (Γ ⊢[PRAAx] matEq (matMul F (vcatMat (tailBlock A' j k) (zeroMat h k) r h k) d (r+h) k)
      (matMul B (vcatMat D' (zeroMat h k) r h k) d (r+h) k) d k) →
    (Γ ⊢[PRAAx] integerRect H r d) →
    (Γ ⊢[PRAAx] matEq (matMul H (signedColumns F d r) r d r) (identityMat r) r r) →
    (Γ ⊢[PRAAx] integerRect L d (r+r)) → (Γ ⊢[PRAAx] isBlockAlgMat E a u v h L) →
    (Γ ⊢[PRAAx] nonzero (determinant (minorBlock X j k h) j)) →
    (Γ ⊢[PRAAx] nonzero (determinant (minorBlock Z j k h) j)) →
    (Γ ⊢[PRAAx] le one Δ) → (Γ ⊢[PRAAx] symmetric J d) →
    (Γ ⊢[PRAAx] matEq (matMul D₁ (x.productRows N h r d) (r+h) (r+h) d)
      (pairRows J F d (r+h)) (r+h) d) →
    (Γ ⊢[PRAAx] matEq (matMul D₂ (y.productRows N h r d) (r+h) (r+h) d)
      (pairRows J B d (r+h)) (r+h) d) →
    (Γ ⊢[PRAAx] rationalEq (scalarAbs (determinant (bordered J K W P d (j+j) (h+h)) (j+j+(h+h))))
      (natCode (w*pw M two*pw Δ (t+t)))) →
    (Γ ⊢[PRAAx] integerRect V d (l*h) ⋏
      matEq (cross J U V d k (l*h)) (zeroMat k (l*h)) k (l*h) ⋏
      matEq (cross J W V d (j+j) (l*h)) (zeroMat (j+j) (l*h)) (j+j) (l*h) ⋏
      matEq (cross J L V d (r+r) (l*h)) (zeroMat (r+r) (l*h)) (r+r) (l*h) ⋏ le one z ⋏
      pw (I*z) two*magnitude δ ≐ pw M two*pw Δ l*denominatorOf δ) := by
  intro d r T Δ J L S U R P W Y O V z X Z I δ front back tail rev ih inv il hl left right
    hd sj first second gram
  have rank := x.shared_rank y N front back tail rev inv left
  ipra_rcases x.shared_basis y N front back tail rev inv left as ⟨iu,ir,ru,ker⟩
  ipra_rcases x.list_orthogonal y sj first second rank ker as ⟨uu,uw,up⟩
  ipra_rcases x.original_list_index y N front back tail rev ih inv il left right as ⟨full,idx⟩
  ipra_rcases projected_selection rank il (integral_selection j k) full as ⟨iw,_,same⟩
  have span := list_span tail inv rank
  ipra_rcases list_field_width width span as ⟨ay,ya⟩
  have count : Γ ⊢[PRAAx] j+j ≐ (t+t)*h := by ipra_rw [cols]; ipra_ring
  ipra_rcases trace_jacobi field star ic basis pow hh hg ig unit hl size count iw iu ir ru sk hw hm
    border hd sj uu uw up ay ya gram as ⟨iv,uv,wv,pos,eq⟩
  have mul := congrMul (same.eqTrans idx).eqSymm (.eqRefl z)
  have sq := (Common.pw_two (Γ := Γ) (I*z)).eqTrans
    ((congrMul mul mul).eqTrans (Common.pw_two _).eqSymm)
  exact .andI iv (.andI uv (.andI wv (.andI (retracted_perp span.andE₂ uv wv) (.andI pos
    ((congrMul sq (.eqRefl (magnitude δ))).eqTrans eq)))))

#print axioms list_jacobi

end LeanProofs.IPRA.Analysis.RationalMetricGraph.Coordinates
