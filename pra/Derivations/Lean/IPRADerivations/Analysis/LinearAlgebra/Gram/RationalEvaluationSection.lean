import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalBasisEvaluatorVector
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalKroneckerCongruence

/-! # A section for simultaneous evaluation on field coordinates

Tensor a row and a column with the identity in the outer dimension.
The column followed by the row gives the identity at the original
precision. In the opposite order their product is block diagonal. -/

set_option autoImplicit false
set_option maxHeartbeats 860000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.Analysis.RationalSplitColumn

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalKroneckerProduct (matKron subst_matKron integralRect_matKron
  matMul_matKron matKron_congr_matEq matKron_id)
open RationalMatrixAlgebra
open RationalMatrixValuation (modAt subst_modAt eqAt transAt kronLeftAt)
open RationalStarAlgebraTraceForm (blockMetric)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p k h L u : PTm n}

def readRow (m h L : PTm n) := matKron (identityMat m) L m m one h

ipra_subst readRow [subst_matKron,subst_identityMat]

theorem readRow_integral (m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (il : Γ ⊢[PRAAx] integralRect p L one h) :
    Γ ⊢[PRAAx] integralRect p (readRow m h L) m (m*h) := by
  have a := integralRect_matKron _ _ _ _ _ _ _ hp (integralRect_identityMat p m hp) il
  ipra_rw [Common.mul_one_right m] at a using [subst_integralRect]
  exact a

theorem inject_integral (m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (iu : Γ ⊢[PRAAx] integralRect p u h one) :
    Γ ⊢[PRAAx] integralRect p (inject m h u) (m*h) m := by
  have a := integralRect_matKron _ _ _ _ _ _ _ hp (integralRect_identityMat p m hp) iu
  ipra_rw [Common.mul_one_right m] at a using [subst_integralRect]
  exact a

theorem inject_readRow (m h u L : PTm n) :
    Γ ⊢[PRAAx] matEq (matMul (inject m h u) (readRow m h L) (m*h) m (m*h))
      (blockMetric (matMul u L h one h) m h) (m*h) (m*h) := by
  let I := identityMat m
  have e := matEq_trans (matMul_matKron (Γ := Γ) I u I L m m m h one h)
    (matKron_congr_matEq (matMul_id_left I m m) (matEq_refl _ h h))
  ipra_rw [Common.mul_one_right m] at e using [subst_matEq,subst_matMul]
  exact e

theorem readRow_inject (m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (lu : Γ ⊢[PRAAx] modAt p k (matMul L u one h one) (identityMat one) one one) :
    Γ ⊢[PRAAx] modAt p k (matMul (readRow m h L) (inject m h u) m (m*h) m)
      (identityMat m) m m := by
  let I := identityMat m
  have prod := matEq_trans (matMul_matKron (Γ := Γ) I L I u m m m one h one)
    (matKron_congr_matEq (matMul_id_left I m m) (matEq_refl _ one one))
  have e := transAt hp (eqAt hp prod)
    (transAt hp (kronLeftAt hp (integralRect_identityMat p m hp) lu) (eqAt hp (matKron_id m one)))
  ipra_rw* [Common.mul_one_right m] at e using [subst_modAt,subst_matMul,subst_identityMat]
  exact e

#print axioms readRow_integral
#print axioms inject_integral
#print axioms inject_readRow
#print axioms readRow_inject

end LeanProofs.IPRA.Analysis.RationalSplitColumn
