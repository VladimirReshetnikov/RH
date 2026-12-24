import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceSplitGenerator
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTensorGenerator
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceNumerator
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalTensorEvaluation
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalKroneckerPower

/-! # Joining the split cyclic actions of two trace orders

For coprime conductors the tensor program gives evaluation rows for
the product conductor. Its action is regular and the original periods
supply a period for the product matrix. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph.TraceOrder

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalCyclicAction (period_matKron)
open RationalIntegralBlocks (integer_kron integral_of_integer)
open RationalKroneckerProduct (matKron integralRect_matKron)
open RationalMatrixAlgebra
open RationalMatrixValuation (tensorRow tensorRowData primitiveRows_kron)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q D E : PTm n}
variable {A B : TraceOrder n} {G H : RowGenerator n}

def RowGenerator.tensor (G H : RowGenerator n) (D E m r : PTm n) : RowGenerator n :=
  ⟨matKron G.T H.T m m r r, matKron G.X H.X m one r one,
    tensorRow G.F H.F, tensorRowData D E m r G.z H.z⟩

theorem SplitGenerator.tensor (l : SplitGenerator Γ q D A G) (t : SplitGenerator Γ q E B H)
    (hq : Γ ⊢[PRAAx] prime q) (hd : Γ ⊢[PRAAx] le one D)
    (he : Γ ⊢[PRAAx] le one E) (hc : Γ ⊢[PRAAx] gcd D E ≐ one) :
    SplitGenerator Γ q (D*E) (A.tensor B) (G.tensor H D E A.dim B.dim) := by
  have v := tensor_valid l.valid t.valid
  refine ⟨v, tensor_generator_regular v.andE₁ v.andE₂.andE₁.andE₁.andE₁ l.regular t.regular,
    integer_kron l.integer t.integer, period_matKron l.period t.period, ?_,
    primitiveRows_kron hq hd he hc (integral_of_integer hq t.integer) t.column l.rows t.rows⟩
  have ix := integralRect_matKron _ _ _ _ _ _ _ hq l.column t.column
  ipra_rw [one_mul one] at ix using [subst_integralRect]
  exact ix

#print axioms SplitGenerator.tensor

end LeanProofs.IPRA.Analysis.RationalMetricGraph.TraceOrder
