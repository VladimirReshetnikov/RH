import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTracePairIndex
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPowerPair

/-! # The exact trace discriminant factor for a power basis

Replace the trace by the top coefficient in the order. On an
integral pairing with right image of field dimension r, this
computes the positive quotient by the r-th power of the
absolute discriminant. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph

open_ipra
open PairedDiscriminants (magnitude)
open RationalBlockAlgebraDeterminant (isRatField isBlockAlgMat)
open RationalBlockRank (count)
open RationalDeterminantPrimeIntegral (integerMatrix)
open RationalIntegralBlocks (integerRect integerBasis integer_basis_trace)
open RationalMatrixAlgebra
open RationalMetricPairing (pairing)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalStarAlgebraTraceForm (basisTraceGram traceForm isStarAlg)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {E a A B X Y L D u v h q G C : PTm n}

def topForm (E C h : PTm n) := twist C (coefficientPair E (pred h) h) h

theorem power_index (field : Γ ⊢[PRAAx] isRatField E a h)
    (star : Γ ⊢[PRAAx] isStarAlg E a C h)
    (ic : Γ ⊢[PRAAx] integerMatrix C h) (basis : Γ ⊢[PRAAx] integerBasis E h)
    (pow : Γ ⊢[PRAAx] powerBasis E h) (hh : Γ ⊢[PRAAx] le one h)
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
    let V := determinant (pairing (traceForm (topForm E C h) G u h) X Y (u*h) q) q
    (Γ ⊢[PRAAx] nonzero U) →
    (Γ ⊢[PRAAx] q ≐ h*r ⋏ magnitude U ≐ magnitude V * pw d r ⋏
      le one (magnitude V) ⋏ le (pw d r) (magnitude U)) := by
  intro T d r U V nz
  have size := Common.pos_of_one_le hh
  have top := Common.pred_lt size
  exact trace_pair_index field star (coefficient_pair star.andE₁ top)
    ic (integer_coefficientPair basis top) (power_unit pow size)
    (integer_basis_trace star ic basis) hg ig ix iy ha ay ya inv nz

#print axioms power_index

end LeanProofs.IPRA.Analysis.RationalMetricGraph
