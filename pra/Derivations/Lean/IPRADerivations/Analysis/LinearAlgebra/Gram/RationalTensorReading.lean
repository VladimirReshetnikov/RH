import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalEvaluationTranslation
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalBasisEvaluatorSelect

/-! # A rational change of basis passes through field evaluation

A copy of U on every coefficient intertwines the regular matrices.
Reading by L and injecting by u therefore give an exact intertwining
by U, without any integrality assumptions on the change of basis. -/

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 17500

namespace LeanProofs.IPRA.Analysis.RationalSplitColumn

open_ipra


open GaussianPolynomialDeterminantTerms (subst_cell)
open RationalArgmin (subst_rationalEq)
open RationalKroneckerProduct (matKron subst_matKron matKron_congr_matEq matMul_matKron)
open RationalMatrixAlgebra
open private unit_at from IPRADerivations.Analysis.LinearAlgebra.Gram.RationalBasisEvaluatorSelect

variable {n : ℕ} {Γ : List (Fm PTm n)} {K A U m h : PTm n}

theorem readRow_tensor (U r m h L : PTm n) :
    Γ ⊢[PRAAx] matEq
      (matMul (readRow r h L) (matKron U (identityMat h) r m h h) r (r*h) (m*h))
      (matMul U (readRow m h L) r m (m*h)) r (m*h) := by
  have left := matEq_trans (matMul_matKron (Γ := Γ) (identityMat r) L U (identityMat h) r r m one h h)
    (matKron_congr_matEq (matMul_id_left U r m) (matMul_id_right L one h))
  have right := matEq_trans (matMul_matKron (Γ := Γ) U (identityMat one) (identityMat m) L r m m one one h)
    (matKron_congr_matEq (matMul_id_right U r m) (matMul_id_left L one h))
  have eq := matEq_trans left (matEq_symm right)
  ipra_rw [Common.mul_one_right m,Common.mul_one_right r] at eq using [subst_matEq,subst_matMul]
  refine matEq_trans eq (matMul_congr_left _ r m (m*h) ?_)
  unfold matEq matEqRow
  ipra_enter [hi,hk] using [subst_cell,subst_rationalEq,subst_matKron,subst_identityMat]
  exact unit_at _ hi hk

theorem evaluation_intertwines (u L : PTm n)
    (act : let Q := matKron U (identityMat h) m m h h
      let d := m*h
      Γ ⊢[PRAAx] matEq (matMul K Q d d d) (matMul Q A d d d) d d) :
    Γ ⊢[PRAAx] matEq (matMul (rationalEvaluation m h u L K) U m m m)
      (matMul U (rationalEvaluation m h u L A) m m m) m m := by
  let d := m*h
  let Q := matKron U (identityMat h) m m h h
  let H := readRow m h L
  let J := inject m h u
  have e := ipra_chain matEq_trans [
    matMul_assoc H K Q m d d d,
    matMul_congr_right H m d d act,
    matEq_symm (matMul_assoc H Q A m d d d),
    matMul_congr_left A m d d (readRow_tensor U m m h L),
    matMul_assoc U H A m m d d]
  exact ipra_chain matEq_trans [
    matMul_assoc (matMul H K m d d) J U m d m m,
    matMul_congr_right _ m d m (matEq_symm (tensor_product U m m h u)),
    matEq_symm (matMul_assoc (matMul H K m d d) Q J m d d m),
    matMul_congr_left J m d m e,
    matMul_assoc U (matMul H A m d d) J m m d m]

#print axioms readRow_tensor
#print axioms evaluation_intertwines

end LeanProofs.IPRA.Analysis.RationalSplitColumn
