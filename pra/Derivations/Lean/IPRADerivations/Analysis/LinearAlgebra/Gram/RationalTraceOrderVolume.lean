import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalDifferentScalar
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalDifferentNorm
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceUnit

/-! # Factoring the trace form through a scalar of known norm -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph

open_ipra
open GaussianRationalL1 (scalarAbs)
open GaussianRationalSyntheticBounds (natCode)
open PairedDiscriminants (magnitude)
open RationalArgmin (rationalEq)
open RationalBlockAlgebraDeterminant (isBlockAlgMat)
open RationalDeterminantPrimeIntegral (integerMatrix)
open RationalMatrixAlgebra
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalStarAlgebraTraceForm (blockMetric isStarAlg inRegAlg basisTraceGram traceForm)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E a C h H G u : PTm n}

theorem trace_order
    (star : Γ ⊢[PRAAx] isStarAlg E a C h)
    (pair : Γ ⊢[PRAAx] multiplicationPair E H h)
    (ic : Γ ⊢[PRAAx] integerMatrix C h)
    (ih : Γ ⊢[PRAAx] integerMatrix H h)
    (invH : Γ ⊢[PRAAx] rationalEq (scalarAbs (determinant H h)) (natCode one))
    (it : Γ ⊢[PRAAx] integerMatrix (basisTraceGram E C h) h)
    (hg : Γ ⊢[PRAAx] isBlockAlgMat E a u u h G) :
    let T := basisTraceGram E C h
    let R := twist C H h
    let W := formScalar R T h
    Γ ⊢[PRAAx] integerMatrix R h ⋏ inRegAlg E a h W ⋏
      rationalEq (scalarAbs (determinant W h)) (natCode (magnitude (determinant T h))) ⋏
      matEq (traceForm T G u h)
        (matMul (traceForm R G u h) (blockMetric W u h) (u*h) (u*h) (u*h)) (u*h) (u*h) := by
  intro T R W
  ipra_rcases trace_unit ic ih star.andE₂.andE₁ invH as ⟨ir,nz,unit⟩
  have scalar := different_scalar star pair nz
  exact .andI ir (.andI scalar (.andI (different_norm nz unit it)
    (trace_scalar star.andE₁ scalar hg (form_factor T nz))))

#print axioms trace_order

end LeanProofs.IPRA.Analysis.RationalMetricGraph
