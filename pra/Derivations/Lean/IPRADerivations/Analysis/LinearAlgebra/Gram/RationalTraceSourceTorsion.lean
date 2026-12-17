import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalSharedListTorsion
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceInclusionFrame
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceStandardSection

/-! # The retained index in the original source coordinates -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 20000

namespace LeanProofs.IPRA.Analysis.RationalIntegralPlane

open_ipra
open RationalBlockMatrices (vcatMat)
open RationalBlockTriangular (zeroMat)
open RationalBorderedColumns (minorBlock initialIndex tailBlock)
open RationalCommonIndex (frameIndex)
open RationalDeterminantPrimeIntegral (integerMatrix)
open RationalIntegralProjection (rank)
open RationalMatrixAlgebra
open RationalMetricGraph.Coordinates (retainedLists)
open RationalMetricPairing (inverse_image)
open RationalPositiveDefiniteInverse (ratInv)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p h j k d b X : PTm n}

theorem source_torsion (P N A C A' C' : PTm n)
    (size : Γ ⊢[PRAAx] p ≐ b+h) (dim : Γ ⊢[PRAAx] d ≐ p+h+(j+k+(j+k)))
    (nx : Γ ⊢[PRAAx] nonzero (determinant X d))
    (ix : Γ ⊢[PRAAx] integerMatrix (ratInv X d) d) :
    let r := j+k
    let x := rows (middleChange P N b h) p h r
    let y := x.compose X p h d r
    let F := inclusions p h r
    let B := sourceColumns X p h r d
    let M := y.products F N h r d
    let Q := x.products B N h r d
    let W := retainedLists F B A A' d j k
    (Γ ⊢[PRAAx] matEq (matMul B (vcatMat (tailBlock A j k) (zeroMat h k) r h k) d (r+h) k)
      (matMul F (vcatMat C (zeroMat h k) r h k) d (r+h) k) d k) →
    (Γ ⊢[PRAAx] matEq (matMul F (vcatMat (tailBlock A' j k) (zeroMat h k) r h k) d (r+h) k)
      (matMul B (vcatMat C' (zeroMat h k) r h k) d (r+h) k) d k) →
    (Γ ⊢[PRAAx] nonzero (determinant (minorBlock M j k h) j)) →
    (Γ ⊢[PRAAx] nonzero (determinant (minorBlock Q j k h) j)) →
    (Γ ⊢[PRAAx] rank W d (j+j) ≐ j+j ⋏ frameIndex W d (j+j) ≐
      frameIndex (sourcePair X p h r d) d (r+r) * (initialIndex M j k h * initialIndex Q j k h)) := by
  intro r x y F B M Q W tail rev left right
  have front := inclusion_frame P N size dim
  have back := x.frame_compose front (inverse_image F (r+h) nx)
  ipra_rcases standard_section dim as ⟨ig,inv⟩
  exact x.original_list_index y N front back tail rev ig inv (source_integral dim ix).andE₂ left right

#print axioms source_torsion

end LeanProofs.IPRA.Analysis.RationalIntegralPlane
