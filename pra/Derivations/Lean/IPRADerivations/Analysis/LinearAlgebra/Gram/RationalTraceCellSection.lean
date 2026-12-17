import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceLatticeJacobi
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceSourceIndex
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceBoundIndex
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceProgramAction

/-! # A bounded complementary section at the original frame index

The two leading minors are computed at the split width. The returned
index uses the original basis change, before positive transport,
and the full width of the two standard lists. -/

set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 30000

namespace LeanProofs.IPRA.Analysis.RationalIntegralPlane

open_ipra
open GaussianRationalSyntheticBounds (natCode)
open PairedDiscriminants (magnitude TraceProgram)
open PairedDiscriminants.TraceProgram (trace_nonsingular)
open RationalBlockAlgebraDeterminant (isBlockAlgMat)
open RationalBlockMatrices (hcatMat vcatMat)
open RationalBlockTriangular (zeroMat)
open RationalBorderMetric (jointSection jointRows pairRows)
open RationalBorderedColumns (tailBlock minorBlock)
open RationalCommonIndex (frameIndex)
open RationalDeterminantPrimeIntegral (integerMatrix)
open RationalFrameIndex (removeColumns)
open RationalIntegralBlocks (integer_basis_trace)
open RationalIntegralSplitting (rest)
open RationalLocalInversion (scaleMat)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram)
open RationalMetricGraph (unitTop)
open RationalMetricGraph.Coordinates (listPair sharedTails)
open RationalMetricPairing (isometry_nonzero)
open RationalPositiveDefiniteInverse (ratInv)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalStarAlgebraTraceForm (basisTraceGram basisTraceGram_symmetric traceForm)
open RationalSymmetricFactorization (symmetric_positive_nonzero)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p : TraceProgram n}
variable {u s h t A D A' D' j k Y X N L₁ L₂ V₀ Q : PTm n}

def cellSection (J F B A A' d j k : PTm n) :=
  let S := sharedTails F B A A' d j k
  let U := RationalFrameIndex.basis S d (k+k)
  let R := RationalFrameIndex.reader S d (k+k)
  let W := listPair F B d j k
  let Y := hcatMat U (removeColumns W U R d (j+j) k) d k (j+j)
  let O := pairRows J Y d (k+(j+j))
  rest (jointSection U R O d k (k+(j+j))) (jointRows R O d k (k+(j+j))) d (k+k+(j+j))

def sourceIndex (X g s u h : PTm n) :=
  frameIndex (sourcePair X (g*h) h (s*h) (u*h)) (u*h) (s*h+s*h)

theorem cell_section (P₀ : PTm n)
    (field : Γ ⊢[PRAAx] p.fieldData h) (pow : Γ ⊢[PRAAx] unitTop p.E h)
    (hh : Γ ⊢[PRAAx] le one h) (dim : Γ ⊢[PRAAx] u ≐ p.g+one+(s+s))
    (pos : Γ ⊢[PRAAx] le one p.g) (hn : Γ ⊢[PRAAx] le one N)
    (width : Γ ⊢[PRAAx] j+k ≐ s*h) (cols : Γ ⊢[PRAAx] j ≐ t*h)
    (lin : Γ ⊢[PRAAx] isBlockAlgMat p.E p.a u u h Y)
    (motion : Y = matMul (positiveAction Q N p.g s h) X (u*h) (u*h) (u*h))
    (nx : Γ ⊢[PRAAx] nonzero (determinant X (u*h)))
    (int : Γ ⊢[PRAAx] integerMatrix (ratInv X (u*h)) (u*h)) :
    let d := u*h
    let r := j+k
    let T := basisTraceGram p.E p.C h
    let J := traceForm T (lattice N p.g s h) u h
    let a := p.g*h
    let x := rows (middleChange P₀ N (monus p.g one*h) h) a h r
    let y := x.compose Y a h d r
    let F := inclusions a h r
    let B := sourceColumns Y a h r d
    let W := y.products F N h r d
    let Z := x.products B N h r d
    let M := magnitude (determinant (minorBlock Z j k h) j)
    let V := cellSection J F B A A' d j k
    (Γ ⊢[PRAAx] matEq (metricGram T P₀ h h) (scaleMat (natCode N) T h h) h h) →
    (Γ ⊢[PRAAx] matEq (metricGram J Y d d) J d d) →
    (Γ ⊢[PRAAx] matEq (matMul B (vcatMat (tailBlock A j k) (zeroMat h k) r h k) d (r+h) k)
      (matMul F (vcatMat D (zeroMat h k) r h k) d (r+h) k) d k) →
    (Γ ⊢[PRAAx] matEq (matMul F (vcatMat (tailBlock A' j k) (zeroMat h k) r h k) d (r+h) k)
      (matMul B (vcatMat D' (zeroMat h k) r h k) d (r+h) k) d k) →
    (Γ ⊢[PRAAx] matEq (matMul B (vcatMat L₁ (identityMat h) r h h) d (r+h) h)
      (matMul F (vcatMat L₂ V₀ r h h) d (r+h) h) d h) →
    (Γ ⊢[PRAAx] nonzero (determinant (minorBlock W j k h) j)) →
    (Γ ⊢[PRAAx] nonzero (determinant (minorBlock Z j k h) j)) →
    (Γ ⊢[PRAAx] planeBound P₀ N T p.g s u h Y V (sourceIndex X p.g s u h*one) M) := by
  intro d r T J a x y F B W Z M V norm iso tail rev last left right
  unfold TraceProgram.fieldData at field
  ipra_rcases field as ⟨alg,star,basis,ic,piv⟩
  have nt := symmetric_positive_nonzero T h (basisTraceGram_symmetric _ _ _ _ star) piv
  ipra_rcases lattice_data N alg.andE₁.andE₁ pos dim as ⟨_,ig,unit⟩
  have ny := isometry_nonzero (trace_nonsingular (integer_basis_trace star ic basis) ig nt unit) iso
  have integral := pulled_integral dim width motion nx ny int
  have idx := source_index dim width motion nx ny int
  have result := lattice_jacobi P₀ alg star ic basis pow hh dim pos hn width cols lin integral
    nt norm iso tail rev last left right
  ipra_rcases result as ⟨_,_,_,_,_,_,_,lift⟩
  exact lift_index_of_product idx lift

#print axioms cell_section

end LeanProofs.IPRA.Analysis.RationalIntegralPlane
