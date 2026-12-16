import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalIntegerAdjoint
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalChartSizes

/-! # The computed adjoint of the product is an integral representative

Only the two evaluated rows require arithmetic input. The product
inherits block linearity and its adjoint stays integral by conjugation. -/

set_option autoImplicit false
set_option maxHeartbeats 950000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.TracePair

open_ipra
open RationalBlockAlgebraDeterminant (isBlockAlgMat)
open RationalDeterminantPrimeIntegral (integerMatrix subst_integerMatrix)
open RationalImageTransport (integer_scale)
open RationalIntegralBlocks (integerRect integer_vcat integer_neg integer_adjoint)
open RationalMatrixAlgebra
open RationalMetricGraph (Coordinates)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalStarAlgebraTraceForm (basisTraceGram starAdjoint isStarAlg)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E a C N h d t Y : PTm n}

theorem order_frame (x : Coordinates n)
    (star : Γ ⊢[PRAAx] isStarAlg E a C h)
    (nz : Γ ⊢[PRAAx] nonzero (determinant (basisTraceGram E C h) h))
    (ic : Γ ⊢[PRAAx] integerMatrix C h)
    (hc : Γ ⊢[PRAAx] isBlockAlgMat E a t d h x.constraint)
    (hn : Γ ⊢[PRAAx] isBlockAlgMat E a one d h x.negPart)
    (hy : Γ ⊢[PRAAx] isBlockAlgMat E a d (t+one) h Y)
    (top : Γ ⊢[PRAAx] integerRect (matMul x.constraint Y (t*h) (d*h) (t*h+h)) (t*h) (t*h+h))
    (bot : Γ ⊢[PRAAx] integerRect (matMul x.negPart Y h (d*h) (t*h+h)) h (t*h+h))
    (prod : Γ ⊢[PRAAx] nonzero (determinant (x.products Y N h (t*h) (d*h)) ((t+one)*h))) :
    let T := basisTraceGram E C h
    let P := starAdjoint T (x.products Y N h (t*h) (d*h)) (t+one) (t+one) h
    Γ ⊢[PRAAx] evaluated x T Y N P t h (d*h) := by
  intro T P
  have width : Γ ⊢[PRAAx] (t+one)*h ≐ t*h+h := by ipra_ring
  have int : Γ ⊢[PRAAx] integerMatrix (x.products Y N h (t*h) (d*h)) ((t+one)*h) := by
    ipra_rw [width] using [subst_integerMatrix]
    exact integer_vcat top (integer_neg (integer_scale N bot))
  have block := x.products_field N star.andE₁.andE₁ hc hn hy
  have adj := integer_adjoint star nz ic block int
  exact .andI top (.andI bot (.andI adj (.andI prod (matEq_refl P _ _))))

#print axioms order_frame

end LeanProofs.IPRA.Analysis.PairedDiscriminants.TracePair
