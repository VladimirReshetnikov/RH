import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalExtensionProduct
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSpanTraceColumn

/-! # Trace columns of mixed products computed before restriction

An ambient operator implementing the second factor need only vanish
on the kernel of the reader. Alternatively, extend each operator by
zero once and take the powers in the ambient space. -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 23000

namespace LeanProofs.IPRA.Analysis.RationalInvariantSubspace

open_ipra
open GaussianPolynomialDeterminantTerms (subst_cell)
open RationalArgmin (subst_rationalEq)
open RationalCyclicAction (power)
open RationalDivision (rationalEq_of_eq)
open RationalMatrixAlgebra
open RationalMatrixAverages (traceColumn traceColumn_at subst_traceColumn)
open RationalMatrixTraceAndProjectors (matTrace_congr_matEq)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A T X Y B L m r : PTm n}

theorem traceColumn_congr (U : PTm 2) (N y : PTm n) (eq : Γ ⊢[PRAAx] matEq X Y m m) :
    Γ ⊢[PRAAx] matEq (traceColumn U N X m y) (traceColumn U N Y m y) N one := by
  unfold matEq matEqRow
  ipra_enter [hi,hj] with [eq] using [subst_matEq,subst_rationalEq,subst_cell,subst_traceColumn]
  ipra_rw [Order.eq_zero_of_lt_one hj] using [subst_rationalEq,subst_cell]
  exact rationalEq_of_eq (ipra_chain [traceColumn_at U _ _ _ hi,
    matTrace_congr_matEq (matMul_congr_right _ _ _ _ eq),← traceColumn_at U _ _ _ hi])

theorem traceColumn_ambient (U : PTm 2) (N y i j : PTm n)
    (a : Γ ⊢[PRAAx] matEq (matMul A B m m r) (matMul B X m r r) m r)
    (t : Γ ⊢[PRAAx] matEq (matMul T B m m r) (matMul B Y m r r) m r)
    (keep : Γ ⊢[PRAAx] matEq (matMul T (matMul B L m r m) m m m) T m m) :
    Γ ⊢[PRAAx] matEq (traceColumn (action U) N (matMul (power X r i) (power Y r (succ j)) r r r)
      r (data B L m r y)) (traceColumn U N (matMul (power A m i) (power T m (succ j)) m m m) m y)
      N one :=
  matEq_trans (traceColumn_restrict U B L _ m r N y)
    (traceColumn_congr U N y (extension_positive_product i j a t keep))

theorem traceColumn_powers (U : PTm 2) (X Y N y i j : PTm n)
    (ret : Γ ⊢[PRAAx] matEq (matMul L B r m r) (identityMat r) r r) :
    Γ ⊢[PRAAx] matEq (traceColumn (action U) N (matMul (power X r i) (power Y r (succ j)) r r r)
      r (data B L m r y))
      (traceColumn U N (matMul (power (extension B L X m r) m i)
        (power (extension B L Y m r) m (succ j)) m m m) m y) N one :=
  matEq_trans (traceColumn_restrict U B L _ m r N y)
    (traceColumn_congr U N y (extension_powers X Y i j ret))

#print axioms traceColumn_congr
#print axioms traceColumn_ambient
#print axioms traceColumn_powers

end LeanProofs.IPRA.Analysis.RationalInvariantSubspace
