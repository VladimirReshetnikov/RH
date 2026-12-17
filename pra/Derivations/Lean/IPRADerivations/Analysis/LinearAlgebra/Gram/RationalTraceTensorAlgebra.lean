import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceTensorUnit

/-! # Commutative algebra laws for tensor multiplication tables -/

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph

open_ipra

open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open RationalKroneckerProduct (matKron matKron_congr_matEq matMul_matKron
  kron_quo_lt lt_factor_right)
open RationalMatrixAlgebra
open RationalStarAlgebraTraceForm (isRatAlg isCommRatAlg subst_isRatAlg subst_isCommRatAlg subst_stdCol
  subst_algCoords regRep subst_regRep colOfMat subst_colOfMat isAlgRightUnit
  isAlgAssoc isAlgComm isRatAlg_assoc_at isCommRatAlg_comm_at)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E F a b h k i j : PTm n}

theorem tensor_basis_product (E F : PTm n) (hi : Γ ⊢[PRAAx] lt i (h*k))
    (hj : Γ ⊢[PRAAx] lt j (h*k)) :
    let T := tensorBasis E F h k
    Γ ⊢[PRAAx] matEq (matMul (entry T i) (entry T j) (h*k) (h*k) (h*k))
      (matKron (matMul (entry E (quo i k)) (entry E (quo j k)) h h h)
        (matMul (entry F (rem i k)) (entry F (rem j k)) k k k) h h k k) (h*k) (h*k) := by
  dsimp only
  ipra_rw [tensorBasis_at E F hi,tensorBasis_at E F hj] using [subst_matEq,subst_matMul]
  exact matMul_matKron _ _ _ _ _ _ _ _ _ _

theorem tensor_assoc (s : Γ ⊢[PRAAx] isRatAlg E a h) (t : Γ ⊢[PRAAx] isRatAlg F b k)
    (hi : Γ ⊢[PRAAx] lt i (h*k)) (hj : Γ ⊢[PRAAx] lt j (h*k)) :
    let T := tensorBasis E F h k
    Γ ⊢[PRAAx] matEq (matMul (entry T i) (entry T j) (h*k) (h*k) (h*k))
      (regRep T (h*k) (colOfMat (entry T i) j (h*k))) (h*k) (h*k) := by
  dsimp only
  refine matEq_trans (tensor_basis_product E F hi hj) (matEq_trans
    (matKron_congr_matEq (isRatAlg_assoc_at s (kron_quo_lt hi) (kron_quo_lt hj))
      (isRatAlg_assoc_at t (div_mod_at (lt_factor_right hi)).andE₂
        (div_mod_at (lt_factor_right hj)).andE₂)) (matEq_symm ?_))
  ipra_rw [tensorBasis_at E F hi] using [subst_matEq,subst_regRep,subst_colOfMat]
  exact tensor_regular _ _ _ _ hj

theorem tensor_commute (s : Γ ⊢[PRAAx] isCommRatAlg E a h) (t : Γ ⊢[PRAAx] isCommRatAlg F b k)
    (hi : Γ ⊢[PRAAx] lt i (h*k)) (hj : Γ ⊢[PRAAx] lt j (h*k)) :
    let T := tensorBasis E F h k
    Γ ⊢[PRAAx] matEq (matMul (entry T i) (entry T j) (h*k) (h*k) (h*k))
      (matMul (entry T j) (entry T i) (h*k) (h*k) (h*k)) (h*k) (h*k) := by
  dsimp only
  refine matEq_trans (tensor_basis_product E F hi hj)
    (matEq_trans ?_ (matEq_symm (tensor_basis_product E F hj hi)))
  exact matKron_congr_matEq (isCommRatAlg_comm_at s (kron_quo_lt hi) (kron_quo_lt hj))
    (isCommRatAlg_comm_at t (div_mod_at (lt_factor_right hi)).andE₂
      (div_mod_at (lt_factor_right hj)).andE₂)

theorem tensor_algebra (s : Γ ⊢[PRAAx] isRatAlg E a h) (t : Γ ⊢[PRAAx] isRatAlg F b k)
    (pos : Γ ⊢[PRAAx] le one (h*k)) :
    Γ ⊢[PRAAx] isRatAlg (tensorBasis E F h k) (simpleTensor a b h k) (h*k) := by
  refine .andI ?_ (.andI (tensor_left_unit s t pos) ?_)
  · unfold isAlgRightUnit
    ipra_enter [hi] with [s,t] using [subst_matEq,subst_algCoords,subst_entry,subst_tensorBasis,
      subst_simpleTensor,subst_stdCol,subst_isRatAlg]
    exact tensor_right_unit s t hi
  · unfold isAlgAssoc
    ipra_enter [hi,hj] with [s,t] using [subst_matEq,subst_matMul,subst_entry,subst_tensorBasis,
      subst_regRep,subst_colOfMat,subst_isRatAlg]
    exact tensor_assoc s t hi hj

theorem tensor_commutative (s : Γ ⊢[PRAAx] isCommRatAlg E a h) (t : Γ ⊢[PRAAx] isCommRatAlg F b k)
    (pos : Γ ⊢[PRAAx] le one (h*k)) :
    Γ ⊢[PRAAx] isCommRatAlg (tensorBasis E F h k) (simpleTensor a b h k) (h*k) := by
  refine .andI (tensor_algebra s.andE₁ t.andE₁ pos) ?_
  unfold isAlgComm
  ipra_enter [hi,hj] with [s,t] using [subst_matEq,subst_matMul,subst_entry,subst_tensorBasis,
    subst_isCommRatAlg]
  exact tensor_commute s t hi hj

#print axioms tensor_algebra
#print axioms tensor_commutative

end LeanProofs.IPRA.Analysis.RationalMetricGraph
