import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalSelectedPairing

/-! # Transport of two coordinate maps under an isometry

If F carries W to Z, the forms of W are the forms of Z composed
with F. Concatenating Z and W then stacks the two coordinate maps. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalSelectedTests

open_ipra
open GaussianRationalRowIndependence (subst_transpose)
open RationalBlockMatrices (hcatMat subst_hcatMat vcatMat subst_vcatMat)
open RationalBlockTriangular (matEq_vcatMat transpose_hcatMat matMul_vcat_left)
open RationalLocalOptimalCarry (transpose_congr_matEq)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram)
open RationalMetricPairing (pairing_isometry_rect)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {H F W Z S L Y b h : PTm n}

theorem pair_action
    (iso : Γ ⊢[PRAAx] matEq (metricGram H F b b) H b b)
    (image : Γ ⊢[PRAAx] matEq (matMul F W b b h) Z b h)
    (row : Γ ⊢[PRAAx] matEq (forms H Z b h) (matMul S L h h b) h b) :
    Γ ⊢[PRAAx] matEq (forms H W b h) (matMul S (matMul L F h b b) h h b) h b := by
  have transport := pairing_isometry_rect H H F W (identityMat b) b b h b iso
  have left := matEq_trans (matMul_congr_left H h b b (transpose_congr_matEq image)) row
  refine matEq_trans (matEq_symm (matMul_id_right _ h b)) (matEq_trans transport ?_)
  exact matEq_trans (matMul_congr_left _ h b b left)
    (matEq_trans (matMul_congr_right _ h b b (matMul_id_right F b b)) (matMul_assoc S L F h h b b))

theorem pair_action_rows
    (iso : Γ ⊢[PRAAx] matEq (metricGram H F b b) H b b)
    (image : Γ ⊢[PRAAx] matEq (matMul F W b b h) Z b h)
    (row : Γ ⊢[PRAAx] matEq (forms H Z b h) (matMul S L h h b) h b)
    (columns : Γ ⊢[PRAAx] matEq Y (hcatMat Z W b h h) b (two*h)) :
    Γ ⊢[PRAAx] matEq (forms H Y b (two*h))
      (vcatMat (matMul S L h h b) (matMul S (matMul L F h b b) h h b) h h b) (two*h) b := by
  have dim : Γ ⊢[PRAAx] two*h ≐ h+h := by ipra_ring
  ipra_rw [dim] at columns using [subst_matEq,subst_hcatMat]
  ipra_rw [dim] using [subst_matEq,forms,subst_matMul,subst_transpose,subst_vcatMat]
  have adj := matEq_trans (transpose_congr_matEq columns) (transpose_hcatMat Z W b h h)
  exact matEq_trans (matMul_congr_left H (h+h) b b adj) (matEq_trans (matMul_vcat_left _ _ H h h b b)
    (matEq_vcatMat row (pair_action iso image row)))

#print axioms pair_action
#print axioms pair_action_rows

end LeanProofs.IPRA.Analysis.RationalSelectedTests
