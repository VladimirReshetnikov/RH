import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalBasisEvaluatorScalar

/-! # Differences and integral columns under basis evaluation -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalSplitColumn

open_ipra
open RationalIntegralBlocks (integerBasis integerRect)
open RationalMatrixAlgebra (matEq)
open RationalMatrixTraceAndProjectors (matSub)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E A B v N h : PTm n}

theorem linear_sub (E A B v N h : PTm n) :
    Γ ⊢[PRAAx] matEq (linear E (matSub A B (v*h) N) v N h)
      (matSub (linear E A v N h) (linear E B v N h) (v*h) (N*h)) (v*h) (N*h) :=
  extend_sub (evaluator E v h) A B (v*h) (v*h) N h

theorem linear_congr (E : PTm n) (eq : Γ ⊢[PRAAx] matEq A B (v*h) N) :
    Γ ⊢[PRAAx] matEq (linear E A v N h) (linear E B v N h) (v*h) (N*h) :=
  extend_congr (evaluator E v h) (v*h) h eq

theorem linear_integer (basis : Γ ⊢[PRAAx] integerBasis E h)
    (ia : Γ ⊢[PRAAx] integerRect A (v*h) N) :
    Γ ⊢[PRAAx] integerRect (linear E A v N h) (v*h) (N*h) :=
  extend_integer h (evaluator_integer v basis) ia

#print axioms linear_sub
#print axioms linear_congr
#print axioms linear_integer

end LeanProofs.IPRA.Analysis.RationalSplitColumn
