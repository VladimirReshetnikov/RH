import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceGraphSource
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalSharedFrameTerm
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalSubframeNormalization

/-! # The source tests for a retained lower cell

The original frames can have a nontrivial isotropic intersection.
Identify the reduced source product and its adjoint with the two
retained products. The determinant test and both numerical values
then follow from the leading minor and the shared columns. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceProgram

open_ipra
open RationalBlockMatrices (vcatMat)
open RationalBlockTriangular (zeroMat)
open RationalBorderedColumns (minorBlock subframe)
open RationalDeterminantPrimeIntegral (integerMatrix)
open RationalIntegralPlane (sourceProducts)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram)
open RationalMetricGraph (Coordinates)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalStarAlgebraTraceForm (basisTraceGram starAdjoint)
open TracePair (reduced_minors shared_term)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p : TraceProgram n} {z : FrameModel n}
variable {c : CutData n} {U u N f X : PTm n}

theorem source_of_lower_cell (x y : Coordinates n) (F B d a k A C A' C' Y R V G : PTm n)
    (hn : Γ ⊢[PRAAx] le one N) (hf : Γ ⊢[PRAAx] le one f) :
    let h := two*f
    let j := z.blocks*h
    let r := j+k
    let T := basisTraceGram p.E p.C h
    let M := sourceProducts X N p.g z.blocks h (u*h)
    let P := starAdjoint T M (z.blocks+one) (z.blocks+one) h
    let L := x.products B N h r d
    let D := determinant (minorBlock L j k h) j
    (Γ ⊢[PRAAx] x.frame F a h r d) →
    (Γ ⊢[PRAAx] y.frame B a h r d) →
    (Γ ⊢[PRAAx] matEq (matMul B (vcatMat (vcatMat A (identityMat k) j k k)
      (zeroMat h k) r h k) d (r+h) k) (matMul F (vcatMat C (zeroMat h k) r h k) d (r+h) k) d k) →
    (Γ ⊢[PRAAx] matEq (matMul F (vcatMat (vcatMat A' (identityMat k) j k k)
      (zeroMat h k) r h k) d (r+h) k) (matMul B (vcatMat C' (zeroMat h k) r h k) d (r+h) k) d k) →
    (Γ ⊢[PRAAx] matEq (matMul B (vcatMat Y (identityMat h) r h h) d (r+h) h)
      (matMul F (vcatMat R V r h h) d (r+h) h) d h) →
    (Γ ⊢[PRAAx] integerMatrix L (r+h)) →
    (Γ ⊢[PRAAx] nonzero (determinant G h)) →
    (Γ ⊢[PRAAx] matEq (metricGram G V h h) G h h) →
    (Γ ⊢[PRAAx] nonzero D) →
    (Γ ⊢[PRAAx] matEq M (subframe L j k h) (j+h) (j+h)) →
    (Γ ⊢[PRAAx] matEq P (subframe (y.products F N h r d) j k h) (j+h) (j+h)) →
    (Γ ⊢[PRAAx] U ≐ z.traceAction T (p.g*h) h (u*h)) →
    (Γ ⊢[PRAAx] c.term ≐ zero) →
    (Γ ⊢[PRAAx] c.minor ≐ pw N h*magnitude D) →
    (Γ ⊢[PRAAx] p.sourceTests c z U u N f X) := by
  intro h j r T M P L D front back tail rev last im nz iso lead left right act term size
  have hh := Common.one_le_mul two f Common.one_le_two hf
  have van := shared_term x y N hh front tail last back rev left right
  ipra_rcases reduced_minors x front tail last im nz iso hn lead left as ⟨det,full,_⟩
  have value := (congrMul (.eqRefl (pw N h)) van).eqTrans (mul_zero _)
  exact .andI det (.andI act (.andI (term.eqTrans value.eqSymm) (size.eqTrans full.eqSymm)))

#print axioms source_of_lower_cell

end LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceProgram
