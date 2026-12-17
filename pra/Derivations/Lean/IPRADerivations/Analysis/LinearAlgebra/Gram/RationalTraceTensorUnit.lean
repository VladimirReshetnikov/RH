import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceTensorColumn

/-! # The unit in the regular representation of a tensor product -/

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph

open_ipra

open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open RationalKroneckerProduct (matKron matKron_congr_matEq matMul_matKron matKron_id
  kron_quo_lt lt_factor_right)
open RationalMatrixAlgebra
open RationalStarAlgebraTraceForm (isRatAlg stdCol algCoords
  subst_algCoords regRep colOfMat_congr_matEq
  isRatAlg_rightUnit_at isRatAlg_leftUnit)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E F a b h k i j : PTm n}

theorem tensor_standard (hi : Γ ⊢[PRAAx] lt i (h*k)) :
    Γ ⊢[PRAAx] matEq (matKron (stdCol h (quo i k)) (stdCol k (rem i k)) h one k one)
      (stdCol (h*k) i) (h*k) one :=
  matEq_trans (matEq_symm (tensor_column (identityMat h) (identityMat k) h k hi))
    (colOfMat_congr_matEq (matKron_id h k) hi)

theorem tensor_on_vector (A B x y : PTm n) (pos : Γ ⊢[PRAAx] le one (h*k)) :
    Γ ⊢[PRAAx] matEq (matMul (matKron A B h h k k) (simpleTensor x y h k) (h*k) (h*k) one)
      (matKron (matMul A x h h one) (matMul B y k k one) h one k one) (h*k) one := by
  refine matEq_trans (matMul_congr_right _ _ _ _ (simple_vector x y pos)) ?_
  have eq := matMul_matKron (Γ := Γ) A B x y h h one k k one
  ipra_rw [Common.mul_one_right (one : PTm n)] at eq using [subst_matEq,subst_matMul]
  exact eq

theorem tensor_right_unit (s : Γ ⊢[PRAAx] isRatAlg E a h) (t : Γ ⊢[PRAAx] isRatAlg F b k)
    (hi : Γ ⊢[PRAAx] lt i (h*k)) :
    Γ ⊢[PRAAx] matEq (algCoords (entry (tensorBasis E F h k) i) (simpleTensor a b h k) (h*k))
      (stdCol (h*k) i) (h*k) one := by
  ipra_rw [tensorBasis_at E F hi] using [subst_matEq,subst_algCoords]
  have pos := lt_of_le_of_lt (zero_le _) hi
  have l := isRatAlg_rightUnit_at s (kron_quo_lt hi)
  have r := isRatAlg_rightUnit_at t (div_mod_at (x := i) (lt_factor_right hi)).andE₂
  exact matEq_trans (tensor_on_vector _ _ a b pos)
    (matEq_trans (tensor_vectors l r) (tensor_standard hi))

theorem tensor_left_unit (s : Γ ⊢[PRAAx] isRatAlg E a h) (t : Γ ⊢[PRAAx] isRatAlg F b k)
    (pos : Γ ⊢[PRAAx] le one (h*k)) :
    Γ ⊢[PRAAx] matEq (regRep (tensorBasis E F h k) (h*k) (simpleTensor a b h k))
      (identityMat (h*k)) (h*k) (h*k) :=
  matEq_trans (tensor_action E F a b pos)
    (matEq_trans (matKron_congr_matEq (isRatAlg_leftUnit s) (isRatAlg_leftUnit t)) (matKron_id h k))

#print axioms tensor_on_vector
#print axioms tensor_right_unit
#print axioms tensor_left_unit

end LeanProofs.IPRA.Analysis.RationalMetricGraph
