import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalRegularAffineLine
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixExpressions

/-! # Translating an integral coordinate line

Subtracting a fixed column changes only the intercept. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalAffineDeterminant

open_ipra
open RationalIntegralBlocks (integerRect integer_add integer_neg)
open RationalMatrixAlgebra (matEq)
open RationalMatrixTraceAndProjectors (matSub)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem translate {X P Q d i : PTm n} (C : PTm n)
    (e : Γ ⊢[PRAAx] matEq X (column P Q d i) d one) :
    Γ ⊢[PRAAx] matEq (matSub X C d one) (column (matSub P C d one) Q d i) d one := by
  unfold column at e ⊢
  ipra_mat_expr [e]

theorem integer_translate {P C d : PTm n} (hp : Γ ⊢[PRAAx] integerRect P d one)
    (hc : Γ ⊢[PRAAx] integerRect C d one) :
    Γ ⊢[PRAAx] integerRect (matSub P C d one) d one :=
  integer_add hp (integer_neg hc)

#print axioms translate
#print axioms integer_translate

end LeanProofs.IPRA.Analysis.RationalAffineDeterminant
