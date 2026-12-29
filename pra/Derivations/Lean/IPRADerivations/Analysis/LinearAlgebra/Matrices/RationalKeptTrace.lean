import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalGroupedCancellation
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalIntertwinedTraceSums

/-! # Passing a fibre test through a weighted trace

Restricting a list of actions to one fibre is compatible with
testing the actions against two fixed matrices. A discarded
action contributes exactly the canonical rational zero. -/

set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.Analysis.RationalMatrixAverages

open_ipra


open RationalAlgebra (multiply_congr)
open RationalArithmetic (multiply select select_one select_zero)
open RationalBlockTriangular (matMul_zero_right)
open RationalDivision (multiply_zero_right)
open RationalGaussianEmbedding (scalarZero)
open RationalMatrixAlgebra
open RationalMatrixFamilies (arguments kept kept_hit kept_miss)
open RationalMatrixTraceAndProjectors (matTrace_congr_matEq matTrace_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A : PTm 2} {c F X m i y v : PTm n}

theorem kept_trace (t : PTm 2) (z j : PTm n)
    (e : Γ ⊢[PRAAx] v ≐ multiply c (test F (matMul X (inst2 A i y) m m m) m)) :
    Γ ⊢[PRAAx] select (eqb (inst2 t i z) j) scalarZero v ≐
      multiply c (test F (matMul X (inst2 (kept t A) i (arguments j m z y)) m m m) m) := by
  ipra_cases (eq_or_ne (inst2 t i z) j) as [hit,miss] with [e]
  · ipra_rw [kept_hit A m y hit] using [subst_multiply,subst_test,subst_matMul]
    exact (select_one _ _ _ (eqb_of_eq hit)).eqTrans e
  ipra_rw [kept_miss A m y miss] using [subst_multiply,subst_test,subst_matMul]
  have zero := matTrace_congr_matEq (Γ := Γ) (matEq_trans
    (matMul_congr_right F m m m (matMul_zero_right m m m X)) (matMul_zero_right m m m F))
  exact ipra_chain [select_zero _ _ _ (eqb_of_ne miss),← multiply_zero_right c,
    ← multiply_congr (.eqRefl c) (zero.wk.eqTrans (matTrace_zero m))]

#print axioms kept_trace

end LeanProofs.IPRA.Analysis.RationalMatrixAverages
