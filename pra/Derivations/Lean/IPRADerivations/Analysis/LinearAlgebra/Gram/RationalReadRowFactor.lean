import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalReadRowLookup
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalSlotSkew

/-! # Removing a factor from repeated row tests

A test by RQ on X is a test by R on (I ⊗ Q)X. This is an exact
identity of rational matrices, so moving the factor costs no
precision and needs no integrality assumption. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 30000

namespace LeanProofs.IPRA.Analysis.RationalSplitColumn

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalKroneckerProduct (matKron_congr_matEq)
open RationalMatrixAlgebra
open RationalMatrixValuation (modAt congrAt)
open RationalStarAlgebraTraceForm (blockMetric)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p k m h R S Q X Y d : PTm n}

theorem readRow_congr (m : PTm n) (e : Γ ⊢[PRAAx] matEq R S one h) :
    Γ ⊢[PRAAx] matEq (readRow m h R) (readRow m h S) m (m*h) := by
  have a := matKron_congr_matEq (matEq_refl (identityMat m) m m) e
  ipra_rw [Common.mul_one_right m] at a using [subst_matEq]
  exact a

theorem readRow_factor (Q X m d : PTm n) (e : Γ ⊢[PRAAx] matEq R S one h) :
    Γ ⊢[PRAAx] matEq
      (matMul (readRow m h R) (matMul (blockMetric Q m h) X (m*h) (m*h) d) m (m*h) d)
      (matMul (readRow m h (matMul S Q one h h)) X m (m*h) d) m d := by
  have r := matEq_trans (readRow_kron (Γ := Γ) (identityMat m) Q m m h R)
    (readRow_congr m (matMul_congr_left Q one h h e))
  exact matEq_trans (matEq_symm (matMul_assoc _ _ _ _ _ _ _))
    (matMul_congr_left X m (m*h) d r)

theorem readRow_factor_at (hp : Γ ⊢[PRAAx] prime p) (e : Γ ⊢[PRAAx] matEq R S one h)
    (a : Γ ⊢[PRAAx] modAt p k (matMul (readRow m h (matMul S Q one h h)) X m (m*h) d)
      (matMul (readRow m h (matMul S Q one h h)) Y m (m*h) d) m d) :
    let U := blockMetric Q m h
    Γ ⊢[PRAAx] modAt p k (matMul (readRow m h R) (matMul U X (m*h) (m*h) d) m (m*h) d)
      (matMul (readRow m h R) (matMul U Y (m*h) (m*h) d) m (m*h) d) m d :=
  congrAt hp a (readRow_factor Q X m d e) (matEq_symm (readRow_factor Q Y m d e))

#print axioms readRow_congr
#print axioms readRow_factor
#print axioms readRow_factor_at

end LeanProofs.IPRA.Analysis.RationalSplitColumn
