import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameScale
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalIntegralFrame

/-! # Integral frames from evaluated coordinate rows

Only the values of the coordinates on Y need to be integral.
The coordinate matrices and the columns Y may themselves be rational. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.TracePair

open_ipra
open RationalDeterminantPrimeIntegral (integerMatrix subst_integerMatrix)
open RationalImageTransport (integer_scale)
open RationalIntegralBlocks (integerRect integer_neg integer_vcat)
open RationalMatrixAlgebra
open RationalMetricGraph (Coordinates)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalStarAlgebraTraceForm (starAdjoint)

variable {n : ℕ} {Γ : List (Fm PTm n)} {Y P N t h d : PTm n}

theorem frame_integer (s : TracePair n) (x : Coordinates n)
    (ic : Γ ⊢[PRAAx] integerRect (matMul x.constraint Y (t*h) d (t*h+h)) (t*h) (t*h+h))
    (ineg : Γ ⊢[PRAAx] integerRect (matMul x.negPart Y h d (t*h+h)) h (t*h+h))
    (ip : Γ ⊢[PRAAx] integerMatrix P ((t+one)*h))
    (nz : Γ ⊢[PRAAx] nonzero (determinant (x.products Y N h (t*h) d) ((t+one)*h)))
    (adj : Γ ⊢[PRAAx] matEq (starAdjoint (s.trace h) (x.products Y N h (t*h) d)
      (t+one) (t+one) h) P ((t+one)*h) ((t+one)*h)) :
    Γ ⊢[PRAAx] s.integralFrame (x.products Y N h (t*h) d) P (x.unscaled Y h (t*h) d) N t h := by
  have dim : Γ ⊢[PRAAx] (t+one)*h ≐ t*h+h := by ipra_ring
  refine .andI ?_ (.andI ip (.andI ?_ (.andI nz (.andI adj ?_))))
  · ipra_rw [dim] using [subst_integerMatrix]
    exact integer_vcat ic (integer_neg (integer_scale N ineg))
  · ipra_rw [dim] using [subst_integerMatrix]
    exact integer_vcat ic (integer_neg ineg)
  · ipra_rw [dim] using [subst_matEq,subst_matMul]
    exact x.products_scale Y N h (t*h) d

#print axioms frame_integer

end LeanProofs.IPRA.Analysis.PairedDiscriminants.TracePair
