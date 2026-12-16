import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPowerTrace
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalEqualImage
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalJointSpan

/-! # Removing the trace discriminant from a joint lattice

Imposing both image conditions changes the integral lattice while
preserving its rational span. Compute the discriminant of the new
basis using the coefficient form on that same span. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000

namespace LeanProofs.IPRA.Analysis.RationalImageIntersection

open_ipra
open GaussianRationalSyntheticBounds (natCode)
open PairedDiscriminants (magnitude)
open RationalBlockAlgebraDeterminant (isRatField isBlockAlgMat)
open RationalBlockRank (count reverse_span)
open RationalDeterminantPrimeIntegral (integerMatrix)
open RationalGramFactors (disc)
open RationalIntegralBlocks (integerBasis)
open RationalLocalInversion (scaleMat)
open RationalMatrixAlgebra
open RationalMetricGraph (powerBasis power_index topForm)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalStarAlgebraTraceForm (basisTraceGram traceForm isStarAlg)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {E a A B V L D u v h q G C : PTm n}
variable {F F' P Q Y Z b m k M : PTm n}

theorem span_trans {U H X W i j r : PTm n}
    (first : Γ ⊢[PRAAx] matEq (matMul U H i j r) V i r)
    (second : Γ ⊢[PRAAx] matEq (matMul V X i r q) W i q) :
    Γ ⊢[PRAAx] matEq (matMul U (matMul H X j r q) i j q) W i q :=
  matEq_trans (matEq_symm (matMul_assoc U H X i j r q))
    (matEq_trans (matMul_congr_left X i r q first) second)

theorem joint_power (field : Γ ⊢[PRAAx] isRatField E a h)
    (star : Γ ⊢[PRAAx] isStarAlg E a C h)
    (ic : Γ ⊢[PRAAx] integerMatrix C h) (basis : Γ ⊢[PRAAx] integerBasis E h)
    (pow : Γ ⊢[PRAAx] powerBasis E h) (hh : Γ ⊢[PRAAx] le one h)
    (hg : Γ ⊢[PRAAx] isBlockAlgMat E a u u h G)
    (ig : Γ ⊢[PRAAx] integerMatrix G (u*h))
    (ha : Γ ⊢[PRAAx] isBlockAlgMat E a u v h A)
    (av : Γ ⊢[PRAAx] matEq (matMul A B (u*h) (v*h) q) V (u*h) q)
    (va : Γ ⊢[PRAAx] matEq (matMul V L (u*h) q (v*h)) A (u*h) (v*h))
    (left : Γ ⊢[PRAAx] matEq (matMul D V q (u*h) q) (identityMat q) q q)
    (hm : Γ ⊢[PRAAx] le one M)
    (first : Γ ⊢[PRAAx] matEq (matMul F V b (u*h) q) (scaleMat (natCode M) (matMul P Y b m q) b q) b q)
    (second : Γ ⊢[PRAAx] matEq (matMul F' V b (u*h) q) (scaleMat (natCode M) (matMul Q Z b k q) b q) b q) :
    let j := u*h
    let T := basisTraceGram E C h
    let d := magnitude (determinant T h)
    let r := count A u v h
    let X := joint V F F' P Q j b b m k q M
    let raw := disc (traceForm T G u h) X j q
    let norm := magnitude (disc (traceForm (topForm E C h) G u h) X j q)
    (Γ ⊢[PRAAx] nonzero raw) →
    (Γ ⊢[PRAAx] q ≐ h*r ⋏ magnitude raw ≐ norm * pw d r ⋏
      le one norm ⋏ le (pw d r) (magnitude raw)) := by
  intro j T d r X raw norm nz
  have span := joint_span left hm first second
  ipra_rcases span as ⟨ix,inv,forward⟩
  have back := reverse_span inv forward
  exact power_index field star ic basis pow hh hg ig ix ix ha (span_trans av forward)
    (span_trans back va) inv nz

#print axioms joint_power

end LeanProofs.IPRA.Analysis.RationalImageIntersection
