import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceTensorGram

/-! # Conjugation on a tensor product of rational algebras -/

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph

open_ipra

open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open RationalKroneckerProduct (matKron subst_matKron matKron_congr_matEq matMul_matKron
  kron_quo_lt lt_factor_right matKron_id)
open RationalMatrixAlgebra
open RationalStarAlgebraTraceForm (isCommRatAlg isStarAlg isStarAlgBasis subst_isStarAlg
  isStarAlg_invol_C isStarAlg_conj_at regRep colOfMat subst_regRep subst_colOfMat)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E F a b C D h k i w : PTm n}

theorem tensor_conj_at (s : Γ ⊢[PRAAx] isStarAlg E a C h)
    (t : Γ ⊢[PRAAx] isStarAlg F b D k) (hi : Γ ⊢[PRAAx] lt i (h*k)) :
    let T := tensorBasis E F h k
    let A := matKron C D h h k k
    Γ ⊢[PRAAx] matEq (matMul A (matMul (entry T i) A (h*k) (h*k) (h*k)) (h*k) (h*k) (h*k))
      (regRep T (h*k) (colOfMat A i (h*k))) (h*k) (h*k) := by
  intro T A
  have inside := matEq_trans
    (matMul_congr_left A (h*k) (h*k) (h*k) (matEq_of_eq (tensorBasis_at E F hi)))
    (matMul_matKron _ _ _ _ h h h k k k)
  refine matEq_trans (matMul_congr_right A _ _ _ inside)
    (matEq_trans (matMul_matKron _ _ _ _ h h h k k k)
      (matEq_trans ?_ (matEq_symm (tensor_regular E F C D hi))))
  exact matKron_congr_matEq (isStarAlg_conj_at s (kron_quo_lt hi))
    (isStarAlg_conj_at t (div_mod_at (lt_factor_right hi)).andE₂)

theorem tensor_star (s : Γ ⊢[PRAAx] isStarAlg E a C h)
    (t : Γ ⊢[PRAAx] isStarAlg F b D k)
    (alg : Γ ⊢[PRAAx] isCommRatAlg (tensorBasis E F h k) w (h*k)) :
    Γ ⊢[PRAAx] isStarAlg (tensorBasis E F h k) w (matKron C D h h k k) (h*k) := by
  refine .andI alg (.andI ?_ ?_)
  · exact matEq_trans (matMul_matKron _ _ _ _ h h h k k k)
      (matEq_trans (matKron_congr_matEq (isStarAlg_invol_C s) (isStarAlg_invol_C t))
        (matKron_id h k))
  · unfold isStarAlgBasis
    ipra_enter [hi] with [s,t] using [subst_matEq,subst_matMul,subst_matKron,subst_entry,
      subst_tensorBasis,subst_regRep,subst_colOfMat,subst_isStarAlg]
    exact tensor_conj_at s t hi

#print axioms tensor_conj_at
#print axioms tensor_star

end LeanProofs.IPRA.Analysis.RationalMetricGraph
