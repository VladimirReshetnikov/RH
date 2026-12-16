import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceBorderDet
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalMovingBlock
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceHermitian
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalBorderLinear
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceBorder

/-! # Realizing a trace pair on the final block of a scalar border

Use the same coordinate inclusion for all the isometries of the
bordered form. The second family is determined by the isometry. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.TracePair

open_ipra
open GaussianRationalSyntheticBounds (natCode)
open RationalBlockAlgebraDeterminant (isRatField isBlockAlgMat isBlockHermitian)
open RationalBlockMatrices (blockDiagMat)
open RationalBorderScale (border)
open RationalDeterminantPrimeIntegral (integerMatrix)
open RationalLocalInversion (scaleMat)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram)
open RationalMetricGraph
open RationalMetricPairing (isometry_nonzero)
open RationalOrthogonalBasis (symmetric_congr_matEq)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalStarAlgebraTraceForm (basisTraceGram basisTraceGram_symmetric isStarAlg blockMetric)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {E a C h g N U : PTm n}

def moving (E a C U N g h : PTm n) : TracePair n :=
  ⟨E, a, C, blockDiagMat (identityMat (g*h)) (border N h) (g*h) h,
    movingTests U (g*h) h, g+one⟩

def bordered (T N g h : PTm n) :=
  blockDiagMat (blockMetric T g h) (scaleMat (natCode N) T h h) (g*h) h

theorem moving_pair (hn : Γ ⊢[PRAAx] le one N)
    (field : Γ ⊢[PRAAx] isRatField E a h)
    (star : Γ ⊢[PRAAx] isStarAlg E a C h)
    (nz : Γ ⊢[PRAAx] nonzero (determinant (basisTraceGram E C h) h))
    (int : Γ ⊢[PRAAx] integerMatrix (basisTraceGram E C h) h)
    (block : Γ ⊢[PRAAx] isBlockAlgMat E a (g+one) (g+one) h U) :
    let s := moving E a C U N g h
    let H := bordered (basisTraceGram E C h) N g h
    let p := g*h
    let b := p+h
    (Γ ⊢[PRAAx] matEq (metricGram H U b b) H b b) →
    (Γ ⊢[PRAAx] s.regular H h ⋏ isBlockHermitian E a C (g+one) h s.G ⋏
      s.motion H h N U (inclusion p h) (inverseLast U p h) (reader p h)) := by
  intro s H p b iso
  have det := trace_border_nonzero g hn nz
  have dim : Γ ⊢[PRAAx] (g+one)*h ≐ g*h+h := by ipra_ring
  have tests := moving_block field.andE₁ block (isometry_nonzero det iso)
    (Prf.eqRefl (g*h)) (Prf.eqRefl (g+one))
  have hg := border_linear N g field.andE₁.andE₁
  have traceEq := trace_border (basisTraceGram E C h) N g h (Γ := Γ)
  have sym := trace_border_symmetric N g (basisTraceGram_symmetric E a C h star)
  have herm := isBlockHermitian_of_trace_symmetric star nz hg (symmetric_congr_matEq traceEq sym)
  have reg : Γ ⊢[PRAAx] s.regular H h :=
    .andI field (.andI star (.andI nz (.andI int (.andI hg (.andI tests traceEq)))))
  exact .andI reg (.andI herm (s.last_motion (N := N) (J := blockMetric (s.trace h) g h)
    dim det iso (matEq_refl H b b) (matEq_refl s.Y b (two*h))))

#print axioms moving_pair

end LeanProofs.IPRA.Analysis.PairedDiscriminants.TracePair
