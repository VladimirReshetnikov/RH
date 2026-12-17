import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceSaturationPower
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalSaturationSpan
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalSectionIndex

/-! # Both arithmetic factors of a trace section determinant

The integral family need not itself be a matrix over the field. Its
rational span determines the exponent of the discriminant, and its
lattice index contributes a separate factor. -/

set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph

open_ipra
open PairedDiscriminants (magnitude)
open RationalBlockAlgebraDeterminant (isRatField isBlockAlgMat)
open RationalBlockRank (count)
open RationalBorderMetric (pairRows)
open RationalCommonIndex (frameIndex)
open RationalDeterminantPrimeIntegral (integerMatrix)
open RationalFrameIndex (saturation_span)
open RationalIntegralBlocks (integerRect integerBasis integer_basis_trace)
open RationalIntegralProjection (sectionOf)
open RationalMatrixAlgebra
open RationalMetricPairing (pairing)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalStarAlgebraTraceForm (basisTraceGram traceForm isStarAlg)
open RationalSymmetricFactorization (symmetric)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {E a C G A X Y Z u v h q : PTm n}

def topSection (E C G Y B u h q : PTm n) :=
  let b := u*h
  let K := RationalFrameIndex.basis Y b q
  let S := sectionOf B q b
  magnitude (determinant (pairing (traceForm (topForm E C h) G u h) S K b q) q)

theorem trace_section_index (field : Γ ⊢[PRAAx] isRatField E a h)
    (star : Γ ⊢[PRAAx] isStarAlg E a C h)
    (ic : Γ ⊢[PRAAx] integerMatrix C h) (basis : Γ ⊢[PRAAx] integerBasis E h)
    (pow : Γ ⊢[PRAAx] unitTop E h) (hh : Γ ⊢[PRAAx] le one h)
    (hg : Γ ⊢[PRAAx] isBlockAlgMat E a u u h G)
    (ig : Γ ⊢[PRAAx] integerMatrix G (u*h))
    (iy : Γ ⊢[PRAAx] integerRect Y (u*h) q)
    (ha : Γ ⊢[PRAAx] isBlockAlgMat E a u v h A)
    (ay : Γ ⊢[PRAAx] matEq (matMul A X (u*h) (v*h) q) Y (u*h) q)
    (ya : Γ ⊢[PRAAx] matEq (matMul Y Z (u*h) q (v*h)) A (u*h) (v*h)) :
    let b := u*h
    let T := basisTraceGram E C h
    let J := traceForm T G u h
    let B := pairRows J Y b q
    let r := count A u v h
    let e := pw (magnitude (determinant T h)) r
    let z := topSection E C G Y B u h q
    let i := magnitude (sectionDet B q b)
    let f := frameIndex Y b q
    (Γ ⊢[PRAAx] symmetric J b) → (Γ ⊢[PRAAx] nonzero (sectionDet B q b)) →
    (Γ ⊢[PRAAx] q ≐ h*r ⋏ le one z ⋏ f*(z*e) ≐ i ⋏ le (f*e) i) := by
  intro b T J B r e z i f sym nz
  have ij := integer_traceForm (integer_basis_trace star ic basis) ig
  ipra_rcases section_index ij iy nz as ⟨full,pos,eq⟩
  ipra_rcases saturation_span iy full ay ya as ⟨ak,ka⟩
  ipra_rcases span_power field star ic basis pow hh hg ig (integral_basis iy full).andE₁
    (integral_section nz) ha ak ka sym pos as ⟨size,prod,live,bound⟩
  exact .andI size (.andI live (.andI ((congrMul (.eqRefl f) prod.eqSymm).eqTrans eq)
    (le_congr (.eqRefl _) eq (mul_le_mul_left f bound))))

#print axioms trace_section_index

end LeanProofs.IPRA.Analysis.RationalMetricGraph
