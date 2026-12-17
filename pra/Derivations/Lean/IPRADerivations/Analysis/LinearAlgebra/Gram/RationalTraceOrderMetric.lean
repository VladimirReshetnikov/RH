import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalIntegralBasisTrace
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceTensorOrder

/-! # The integral positive metric of a bounded trace order -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph

open_ipra
open RationalDeterminantOrder (dual_bounds)
open RationalDeterminantPrimeIntegral (integerMatrix)
open RationalIntegralBlocks (integer_basis_trace)
open RationalStarAlgebraTraceForm (basisTraceGram basisTraceGram_symmetric)
open RationalSymmetricFactorization (symmetric positivePivots)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E a C h X p N : PTm n}

theorem bounded_order_metric (ord : Γ ⊢[PRAAx] boundedOrder E a C h X p N) :
    let T := basisTraceGram E C h
    Γ ⊢[PRAAx] symmetric T h ⋏ positivePivots T h ⋏ integerMatrix T h := by
  unfold boundedOrder at ord
  ipra_rcases ord as ⟨_,star,basis,ic,_,witness⟩
  have sym := basisTraceGram_symmetric _ _ _ _ star
  exact .andI sym (.andI (dual_bounds sym witness).andE₁ (integer_basis_trace star ic basis))

#print axioms bounded_order_metric

end LeanProofs.IPRA.Analysis.RationalMetricGraph
