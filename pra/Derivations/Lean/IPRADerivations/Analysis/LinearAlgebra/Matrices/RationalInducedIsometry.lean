import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalColumnTransport
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalLiftChainExchange

/-! # Transfer of metric preservation along a linear map

An intertwining relation suffices to pull back the metric identity.
The pullback can be degenerate and the map need not be injective. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalIndependentColumns

open_ipra
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram)
open RationalLiftChainExchange (metricGram_congr_matEq)

variable {n : ℕ} {Γ : List (Fm PTm n)} {G H F E T V b k : PTm n}

theorem isometry_congr (g : Γ ⊢[PRAAx] matEq G H k k)
    (v : Γ ⊢[PRAAx] matEq V T k k)
    (h : Γ ⊢[PRAAx] matEq (metricGram H T k k) H k k) :
    Γ ⊢[PRAAx] matEq (metricGram G V k k) G k k :=
  matEq_trans (metricGram_congr_matEq g v) (matEq_trans h (matEq_symm g))

theorem induced_isometry (act : Γ ⊢[PRAAx] matEq (matMul F T b k k) (matMul E F b b k) b k)
    (iso : Γ ⊢[PRAAx] matEq (metricGram G E b b) G b b) :
    Γ ⊢[PRAAx] matEq (metricGram (metricGram G F b k) T k k) (metricGram G F b k) k k :=
  matEq_trans (matEq_symm (gram_product G F T b k k))
    (matEq_trans (metricGram_congr_matEq (matEq_refl G b b) act)
      (matEq_trans (gram_product G E F b b k) (metricGram_congr_matEq iso (matEq_refl F b k))))

#print axioms isometry_congr
#print axioms induced_isometry

end LeanProofs.IPRA.Analysis.RationalIndependentColumns
