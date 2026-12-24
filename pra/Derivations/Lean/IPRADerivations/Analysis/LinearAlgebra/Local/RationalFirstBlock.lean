import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalLatticeRowBasis
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceNumerator
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceTensorLine

/-! # Projection to the first block

The same matrix acts on each block. Any linear combination of the
blocks respects this action, including extraction of block zero. -/

set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.Analysis.RationalFirstBlock

open_ipra
open RationalIntegralBlocks (integerRect subst_integerRect integer_kron integer_identity)
open RationalKroneckerProduct (matKron subst_matKron matMul_matKron matKron_congr_matEq)
open RationalLatticeBox (stdRow subst_stdRow integer_stdRow)
open RationalMatrixAlgebra
open RationalMetricGraph (kron_one_left)

variable {k : ℕ} {Γ : List (Fm PTm k)} {n d h : PTm k}

def projection (n h : PTm k) := matKron (stdRow n zero) (identityMat h) one n h h

ipra_subst projection [subst_matKron,subst_stdRow,subst_identityMat]

theorem projection_integer (hn : Γ ⊢[PRAAx] le one n) (dim : Γ ⊢[PRAAx] d ≐ n * h) :
    Γ ⊢[PRAAx] integerRect (projection n h) h d := by
  have row := integer_kron (integer_stdRow (i := zero) hn) (integer_identity h)
  ipra_rw [one_mul h] at row using [subst_integerRect]
  ipra_rw [dim] using [subst_integerRect]
  exact row

theorem block_action (L B r n h : PTm k) :
    let P := matKron L (identityMat h) r n h h
    Γ ⊢[PRAAx] matEq
      (matMul (matKron (identityMat r) B r r h h) P (r*h) (r*h) (n*h))
      (matMul P (matKron (identityMat n) B n n h h) (r*h) (n*h) (n*h)) (r*h) (n*h) := by
  intro P
  exact ipra_chain matEq_trans [
    matMul_matKron (identityMat r) B L (identityMat h) r r n h h h,
    matKron_congr_matEq (matMul_id_left L r n) (matMul_id_right B h h),
    matEq_symm (matKron_congr_matEq (matMul_id_right L r n) (matMul_id_left B h h)),
    matEq_symm (matMul_matKron L (identityMat h) (identityMat n) B r n n h h h)]

theorem projection_action (B : PTm k) (dim : Γ ⊢[PRAAx] d ≐ n * h) :
    Γ ⊢[PRAAx] matEq (matMul B (projection n h) h h d)
      (matMul (projection n h) (matKron (identityMat n) B n n h h) h d d) h d := by
  have eq := block_action (Γ := Γ) (stdRow n zero) B one n h
  ipra_rw [one_mul h] at eq using [subst_matEq,subst_matMul]
  ipra_rw [dim] using [subst_matEq,subst_matMul]
  exact matEq_trans (matMul_congr_left (projection n h) h h (n*h)
    (matEq_symm (kron_one_left B h h))) eq

#print axioms subst_projection
#print axioms projection_integer
#print axioms block_action
#print axioms projection_action

end LeanProofs.IPRA.Analysis.RationalFirstBlock
