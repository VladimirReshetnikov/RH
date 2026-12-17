import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCyclicCommutation
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceTensorUnit

/-! # The projection onto a line in the first tensor factor -/

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph

open_ipra

open GaussianPolynomialDeterminantTerms (cell subst_cell)
open RationalAlgebra (multiply_congr)
open RationalArgmin (subst_rationalEq)
open RationalCyclicAction (commutes)
open RationalDivision (rationalEq_of_eq rationalEq_trans rationalEq_recode multiply_one_left)
open RationalKroneckerProduct (matKron subst_matKron matKron_read matMul_matKron matKron_congr_matEq)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {a b h k L v P M : PTm n}

theorem kron_one_left (A m r : PTm n) :
    Γ ⊢[PRAAx] matEq (matKron (identityMat one) A one one m r) A m r := by
  unfold matEq matEqRow
  ipra_enter [hi,hj] using [subst_cell,subst_rationalEq,subst_matKron,subst_identityMat]
  ipra_scope [i,j] sh Δ
  have hz : Δ ⊢[PRAAx] lt zero one := le_refl one
  have read := matKron_read (identityMat one) (sh A) one one (sh m) (sh r) zero i zero j hz hi hz hj
  have eq := cell_congr (Γ := Δ) (.eqRefl (matKron (identityMat one) (sh A) one one (sh m) (sh r)))
    (show Δ ⊢[PRAAx] i ≐ sh m*zero+i by ipra_ring) (show Δ ⊢[PRAAx] j ≐ sh r*zero+j by ipra_ring)
  exact rationalEq_trans (rationalEq_of_eq (eq.eqTrans (read.eqTrans
    ((multiply_congr (identityMat_diag _ _ _ hz hz (.eqRefl _)) (.eqRefl _)).eqTrans
      (multiply_one_left _))))) (rationalEq_recode _)

def lineMap (a L h k : PTm n) := matKron (matMul a L h one h) (identityMat k) h h k k

def readLine (L v h k : PTm n) := matMul (matKron L (identityMat k) one h k k) v k (h*k) one

theorem line_vector (a v h k : PTm n) :
    Γ ⊢[PRAAx] matEq (matMul (matKron a (identityMat k) h one k k) v (h*k) k one)
      (matKron a v h one k one) (h*k) one := by
  have e := matMul_matKron (Γ := Γ) a (identityMat k) (identityMat one) v h one one k k one
  ipra_rw [one_mul k,one_mul (one : PTm n)] at e using [subst_matEq,subst_matMul]
  exact matEq_trans (matMul_congr_right _ _ _ _ (matEq_symm (kron_one_left v k one)))
    (matEq_trans e (tensor_vectors (matMul_id_right _ _ _) (matMul_id_left _ _ _)))

theorem line_action (a L v : PTm n) (pos : Γ ⊢[PRAAx] le one (h*k)) :
    Γ ⊢[PRAAx] matEq (matMul (lineMap a L h k) v (h*k) (h*k) one)
      (simpleTensor a (readLine L v h k) h k) (h*k) one := by
  have e := matMul_matKron (Γ := Γ) a (identityMat k) L (identityMat k) h one h k k k
  ipra_rw [one_mul k] at e using [subst_matEq,subst_matMul]
  have fac := matEq_trans e (matKron_congr_matEq (matEq_refl _ _ _) (matMul_id_left _ _ _))
  exact matEq_trans (matMul_congr_left _ _ _ _ (matEq_symm fac))
    (matEq_trans (matMul_assoc _ _ _ _ _ _ _) (matEq_trans (line_vector _ _ _ _)
      (matEq_symm (simple_vector _ _ pos))))

theorem line_fix (b k : PTm n) (inv : Γ ⊢[PRAAx] matEq (matMul L a one h one) (identityMat one) one one)
    (pos : Γ ⊢[PRAAx] le one (h*k)) :
    Γ ⊢[PRAAx] matEq (matMul (lineMap a L h k) (simpleTensor a b h k) (h*k) (h*k) one)
      (simpleTensor a b h k) (h*k) one := by
  have left := matEq_trans (matMul_assoc a L a h one h one)
    (matEq_trans (matMul_congr_right _ _ _ _ inv) (matMul_id_right _ _ _))
  exact matEq_trans (tensor_on_vector _ _ a b pos)
    (matEq_trans (tensor_vectors left (matMul_id_left _ _ _)) (matEq_symm (simple_vector _ _ pos)))

#print axioms line_action
#print axioms line_fix

end LeanProofs.IPRA.Analysis.RationalMetricGraph
