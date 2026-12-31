import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalCayleyTraceAdjoint
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalOrthogonalKron
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTensorReading
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalKroneckerCongruence
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPrecisionLoss

/-! # Reading a skew parameter at a residue component

For W = I ⊗ L the action of X ⊗ S is determined by LS. If L kills
the adjoint of S at the same precision, taking the skew part leaves
this action unchanged. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 40000

namespace LeanProofs.IPRA.Analysis

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalBlockTriangular (zeroMat)
open RationalKroneckerProduct (matKron matMul_matKron matKron_congr_matEq)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricAdjoint matSub_zero_right)
open RationalMatrixTranspose (integralRect_transpose)
open RationalMatrixValuation (modAt subst_modAt subst_bound eqAt transAt congrAt kronLeftAt
  of_equal tensor_integral_left difference)
open RationalStarAlgebraTraceForm (basisTraceGram starAdjoint_matKron)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p k E C X S L R m r h : PTm n}

namespace RationalSplitColumn

theorem readRow_kron (X S m r h L : PTm n) :
    Γ ⊢[PRAAx] matEq (matMul (readRow m h L) (matKron X S m r h h) m (m*h) (r*h))
      (matKron X (matMul L S one h h) m r one h) m (r*h) := by
  have e := matEq_trans (matMul_matKron (Γ := Γ) (identityMat m) L X S m m r one h h)
    (matKron_congr_matEq (matMul_id_left X m r) (matEq_refl _ one h))
  ipra_rw [Common.mul_one_right m] at e using [subst_matEq,subst_matMul]
  exact e

theorem readRow_kron_at (hp : Γ ⊢[PRAAx] prime p)
    (ix : Γ ⊢[PRAAx] integralRect p X m r)
    (act : Γ ⊢[PRAAx] modAt p k (matMul L S one h h) R one h) :
    Γ ⊢[PRAAx] modAt p k (matMul (readRow m h L) (matKron X S m r h h) m (m*h) (r*h))
      (matMul X (readRow r h R) m r (r*h)) m (r*h) := by
  have e := transAt hp (kronLeftAt hp ix act)
    (eqAt hp (matKron_congr_matEq (matEq_refl X m r) (matEq_symm (matMul_id_right R one h))))
  ipra_rw [Common.mul_one_right m] at e using [subst_modAt]
  exact congrAt hp e (readRow_kron X S m r h L)
    (matEq_trans (matEq_symm (readRow_kron X (identityMat h) m r h R)) (readRow_tensor X m r h R))

theorem readRow_kron_zero (hp : Γ ⊢[PRAAx] prime p)
    (ix : Γ ⊢[PRAAx] integralRect p X m r)
    (kill : Γ ⊢[PRAAx] modAt p k (matMul L S one h h) (zeroMat one h) one h) :
    Γ ⊢[PRAAx] modAt p k (matMul (readRow m h L) (matKron X S m r h h) m (m*h) (r*h))
      (zeroMat m (r*h)) m (r*h) := by
  have e := tensor_integral_left hp ix (of_equal hp (matEq_symm (matSub_zero_right _ _ _)) kill)
  ipra_rw [Common.mul_one_right m] at e using [subst_bound]
  exact of_equal hp (matEq_trans (matSub_zero_right _ _ _) (readRow_kron X S m r h L)) e

#print axioms readRow_kron
#print axioms readRow_kron_at
#print axioms readRow_kron_zero

end RationalSplitColumn

namespace RationalDoubleCoset

open RationalSplitColumn (readRow_kron_at readRow_kron_zero)

theorem slot_skew_action {Y : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (ix : Γ ⊢[PRAAx] integralRect p X m m)
    (act : Γ ⊢[PRAAx] modAt p k (matMul (RationalSplitColumn.readRow m h L)
      (matKron X S m m h h) m (m*h) (m*h)) Y m (m*h))
    (adj : Γ ⊢[PRAAx] modAt p k (matMul L (metricAdjoint (basisTraceGram E C h) S h)
      one h h) (zeroMat one h) one h) :
    Γ ⊢[PRAAx] modAt p k (matMul (RationalSplitColumn.readRow m h L)
      (traceSkew E C m h (matKron X S m m h h)) m (m*h) (m*h)) Y m (m*h) := by
  have kill := readRow_kron_zero hp (integralRect_transpose _ _ _ _ ix) adj
  have back := transAt hp (eqAt hp (matMul_congr_right (RationalSplitColumn.readRow m h L) m _ _
    (starAdjoint_matKron (basisTraceGram E C h) X S m m h))) kill
  unfold traceSkew
  exact of_equal hp (by ipra_mat_expr) (difference hp act back)

theorem slot_skew_hit (hp : Γ ⊢[PRAAx] prime p) (ix : Γ ⊢[PRAAx] integralRect p X m m)
    (act : Γ ⊢[PRAAx] modAt p k (matMul L S one h h) L one h)
    (adj : Γ ⊢[PRAAx] modAt p k (matMul L (metricAdjoint (basisTraceGram E C h) S h)
      one h h) (zeroMat one h) one h) :
    let W := RationalSplitColumn.readRow m h L
    Γ ⊢[PRAAx] modAt p k (matMul W (traceSkew E C m h (matKron X S m m h h)) m (m*h) (m*h))
      (matMul X W m m (m*h)) m (m*h) :=
  slot_skew_action hp ix (readRow_kron_at hp ix act) adj

theorem slot_skew_zero (hp : Γ ⊢[PRAAx] prime p) (ix : Γ ⊢[PRAAx] integralRect p X m m)
    (kill : Γ ⊢[PRAAx] modAt p k (matMul L S one h h) (zeroMat one h) one h)
    (adj : Γ ⊢[PRAAx] modAt p k (matMul L (metricAdjoint (basisTraceGram E C h) S h)
      one h h) (zeroMat one h) one h) :
    let W := RationalSplitColumn.readRow m h L
    Γ ⊢[PRAAx] modAt p k (matMul W (traceSkew E C m h (matKron X S m m h h)) m (m*h) (m*h))
      (zeroMat m (m*h)) m (m*h) :=
  slot_skew_action hp ix (readRow_kron_zero hp ix kill) adj

#print axioms slot_skew_action
#print axioms slot_skew_hit
#print axioms slot_skew_zero

end RationalDoubleCoset

end LeanProofs.IPRA.Analysis
