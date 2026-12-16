import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceOrderVolume
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceNumerator
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockImageIndex

/-! # The trace discriminant in the determinant of an integral pairing

A unimodular multiplication pairing identifies the determinant left
over after removing the field discriminant. The columns on the right
need only span a field subspace over the rationals. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph

open_ipra
open GaussianRationalL1 (scalarAbs)
open GaussianRationalSyntheticBounds (natCode)
open RationalArgmin (rationalEq)
open PairedDiscriminants (magnitude)
open RationalBlockAlgebraDeterminant (isRatField isBlockAlgMat)
open RationalBlockRank (count image_index)
open RationalDeterminantPrimeIntegral (integerMatrix)
open RationalIntegralBlocks (integerRect)
open RationalMatrixAlgebra
open RationalMetricPairing (pairing)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalStarAlgebraTraceForm (basisTraceGram traceForm isStarAlg)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {E a A B X Y L D u v h q G H C : PTm n}

theorem trace_pair_index (field : Γ ⊢[PRAAx] isRatField E a h)
    (star : Γ ⊢[PRAAx] isStarAlg E a C h)
    (pair : Γ ⊢[PRAAx] multiplicationPair E H h)
    (ic : Γ ⊢[PRAAx] integerMatrix C h)
    (ih : Γ ⊢[PRAAx] integerMatrix H h)
    (invH : Γ ⊢[PRAAx] rationalEq (scalarAbs (determinant H h)) (natCode one))
    (it : Γ ⊢[PRAAx] integerMatrix (basisTraceGram E C h) h)
    (hg : Γ ⊢[PRAAx] isBlockAlgMat E a u u h G)
    (ig : Γ ⊢[PRAAx] integerMatrix G (u*h))
    (ix : Γ ⊢[PRAAx] integerRect X (u*h) q) (iy : Γ ⊢[PRAAx] integerRect Y (u*h) q)
    (ha : Γ ⊢[PRAAx] isBlockAlgMat E a u v h A)
    (ay : Γ ⊢[PRAAx] matEq (matMul A B (u*h) (v*h) q) Y (u*h) q)
    (ya : Γ ⊢[PRAAx] matEq (matMul Y L (u*h) q (v*h)) A (u*h) (v*h))
    (inv : Γ ⊢[PRAAx] matEq (matMul D Y q (u*h) q) (identityMat q) q q) :
    let T := basisTraceGram E C h
    let d := magnitude (determinant T h)
    let r := count A u v h
    let U := determinant (pairing (traceForm T G u h) X Y (u*h) q) q
    let V := determinant (pairing (traceForm (twist C H h) G u h) X Y (u*h) q) q
    (Γ ⊢[PRAAx] nonzero U) →
    (Γ ⊢[PRAAx] q ≐ h*r ⋏ magnitude U ≐ magnitude V * pw d r ⋏
      le one (magnitude V) ⋏ le (pw d r) (magnitude U)) := by
  intro T d r U V nz
  ipra_rcases trace_order star pair ic ih invH it hg as ⟨ir,hw,norm,eq⟩
  exact image_index field ha hw ay ya inv eq norm
    (integral_trace_pair it ig ix iy) (integral_trace_pair ir ig ix iy) nz

#print axioms trace_pair_index

end LeanProofs.IPRA.Analysis.RationalMetricGraph
