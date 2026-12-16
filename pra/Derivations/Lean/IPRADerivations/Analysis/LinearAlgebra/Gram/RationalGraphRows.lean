import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalSelectedPairing

/-! # Reading metric rows along a section in the kernel of the constraints

Multiplication by Xᵀ removes the Rᵀ L term. The remaining Lᵀ R term
records the correction on columns outside the kernel. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph

open_ipra
open GaussianRationalRowIndependence (transpose subst_transpose)
open RationalBlockTriangular (zeroMat transpose_identityMat transpose_zeroMat matMul_zero_left
  matAdd subst_matAdd matAdd_congr_matEq matAdd_zero_left)
open RationalLocalExceptional (matMul_add_right)
open RationalLocalOptimalCarry (transpose_matMul transpose_congr_matEq)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram subst_metricGram)
open RationalSelectedTests (forms evaluate)

variable {n : ℕ} {Γ : List (Fm PTm n)} {H G A B R L X b d r : PTm n}

def balance (H G A B R L b d r : PTm n) :=
  matEq (metricGram H A b d) (matAdd (metricGram G B b d)
    (matAdd (matMul (transpose R r d) L d r d) (matMul (transpose L r d) R d r d) d d) d d) d d

ipra_subst balance [subst_matEq,subst_metricGram,subst_matAdd,subst_matMul,subst_transpose]

theorem graph_rows (bal : Γ ⊢[PRAAx] balance H G A B R L b d r)
    (sec : Γ ⊢[PRAAx] matEq (matMul A X b d b) (identityMat b) b b)
    (ker : Γ ⊢[PRAAx] matEq (matMul R X r d b) (zeroMat r b) r b) :
    let F := matMul B X b d b
    Γ ⊢[PRAAx] matEq (matMul H A b b d) (matAdd (matMul (forms G F b b) B b b d)
      (matMul (transpose (matMul L X r d b) r b) R b r d) b d) b d := by
  intro F
  let T := transpose X d b
  have unit := matEq_trans (transpose_congr_matEq sec) (transpose_identityMat b)
  have left := matEq_trans (matMul_congr_left H b b b unit) (matMul_id_left H b b)
  have zero := matEq_trans (matEq_symm (transpose_matMul R X r d b))
    (matEq_trans (transpose_congr_matEq ker) (transpose_zeroMat r b))
  refine matEq_trans (matEq_symm (matMul_congr_left A b b d left)) ?_
  refine matEq_trans (evaluate H A X A b d b d) (matEq_trans (matMul_congr_right T b d d bal) ?_)
  refine matEq_trans (matMul_add_right T _ _ b d d) (matAdd_congr_matEq
    (matEq_symm (evaluate G B X B b d b d)) ?_)
  refine matEq_trans (matMul_add_right T _ _ b d d) ?_
  refine matEq_trans (matAdd_congr_matEq ?_ ?_) (matAdd_zero_left _ b d)
  · exact matEq_trans (matEq_symm (matMul_assoc T _ L b d r d))
      (matEq_trans (matMul_congr_left L b r d zero) (matMul_zero_left b r d L))
  exact matEq_trans (matEq_symm (matMul_assoc T _ R b d r d))
    (matMul_congr_left R b r d (matEq_symm (transpose_matMul L X r d b)))

#print axioms graph_rows

end LeanProofs.IPRA.Analysis.RationalMetricGraph
