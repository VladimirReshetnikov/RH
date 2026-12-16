import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalBorderMetric
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixTraceAndProjectors

/-! # Reordering the row blocks of a Euclidean Gram matrix -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph

open_ipra
open RationalBlockMatrices (vcatMat)
open RationalBlockTriangular (matAdd matAdd_assoc matAdd_comm matAdd_congr_matEq)
open RationalBorderMetric (cross_vcat)
open RationalLocalDefect (matEq_identityMat_blockDiag)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram subst_metricGram)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem stack_gram (A B p q d : PTm n) :
    Γ ⊢[PRAAx] matEq (metricGram (identityMat (p+q)) (vcatMat A B p q d) (p+q) d)
      (matAdd (metricGram (identityMat p) A p d) (metricGram (identityMat q) B q d) d d) d d :=
  matEq_trans (matMul_congr_left _ d (p+q) d
    (matMul_congr_right _ d (p+q) (p+q) (matEq_identityMat_blockDiag p q)))
    (cross_vcat _ _ A B A B p q d d)

private theorem four_stacks (A B C D p q r s d : PTm n) {m : PTm n}
    (dim : Γ ⊢[PRAAx] m ≐ p+q+(r+s)) :
    Γ ⊢[PRAAx] matEq (metricGram (identityMat m)
      (vcatMat (vcatMat A B p q d) (vcatMat C D r s d) (p+q) (r+s) d) m d)
      (matAdd (matAdd (metricGram (identityMat p) A p d) (metricGram (identityMat q) B q d) d d)
        (matAdd (metricGram (identityMat r) C r d) (metricGram (identityMat s) D s d) d d) d d) d d := by
  ipra_rw [dim] using [subst_matEq,subst_metricGram,subst_identityMat]
  exact matEq_trans (stack_gram _ _ (p+q) (r+s) d)
    (matAdd_congr_matEq (stack_gram A B p q d) (stack_gram C D r s d))

private theorem rotate (A B C D d : PTm n) :
    Γ ⊢[PRAAx] matEq (matAdd (matAdd A B d d) (matAdd C D d d) d d)
      (matAdd (matAdd A C d d) (matAdd D B d d) d d) d d := by
  refine matEq_trans (matAdd_assoc A B _ d d) (matEq_trans ?_ (matEq_symm (matAdd_assoc A C _ d d)))
  exact matAdd_congr_matEq (matEq_refl A d d)
    (matEq_trans (matAdd_comm B _ d d) (matAdd_assoc C D B d d))

theorem reorder_gram (A B C D p h r d : PTm n) (dim : Γ ⊢[PRAAx] d ≐ p+h+(r+r)) :
    Γ ⊢[PRAAx] matEq (metricGram (identityMat d)
      (vcatMat (vcatMat A B p h d) (vcatMat C D r r d) (p+h) (r+r) d) d d)
      (metricGram (identityMat d)
        (vcatMat (vcatMat A C p r d) (vcatMat D B r h d) (p+r) (r+h) d) d d) d d := by
  have rows : Γ ⊢[PRAAx] d ≐ p+r+(r+h) := dim.eqTrans (by ipra_ring)
  exact matEq_trans (four_stacks A B C D p h r r d dim) (matEq_trans (rotate _ _ _ _ d)
    (matEq_symm (four_stacks A C D B p r r h d rows)))

theorem reorder_constraints (A B C D p h r d : PTm n) (dim : Γ ⊢[PRAAx] d ≐ p+h+(r+r)) :
    Γ ⊢[PRAAx] matEq (metricGram (identityMat d)
      (vcatMat (vcatMat A B p h d) (vcatMat C D r r d) (p+h) (r+r) d) d d)
      (metricGram (identityMat d)
        (vcatMat (vcatMat D C r r d) (vcatMat A B p h d) (r+r) (p+h) d) d d) d d := by
  have rows : Γ ⊢[PRAAx] d ≐ r+r+(p+h) := dim.eqTrans (add_comm _ _)
  refine matEq_trans (four_stacks A B C D p h r r d dim)
    (matEq_trans ?_ (matEq_symm (four_stacks D C A B r r p h d rows)))
  exact matEq_trans (matAdd_comm _ _ d d)
    (matAdd_congr_matEq (matAdd_comm _ _ d d) (matEq_refl _ d d))

#print axioms stack_gram
#print axioms reorder_gram
#print axioms reorder_constraints

end LeanProofs.IPRA.Analysis.RationalMetricGraph
