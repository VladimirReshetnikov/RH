import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockPartitions
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixExpressions

/-! # The two summands of a block diagonal action

The coordinate projections are the block rows upper and lower.
Their transposes insert a vector into one summand with zeros in the
other. Both pairs of maps intertwine the corresponding actions. -/

set_option autoImplicit false
set_option maxHeartbeats 520000

namespace LeanProofs.IPRA.Analysis.RationalEqualizerTrace

open_ipra
open GaussianRationalRowIndependence (transpose)
open RationalBlockMatrices (vcatMat subst_vcatMat blockDiagMat)
open RationalBlockPartitions (upper lower top bot)
open RationalBlockTriangular (zeroMat subst_zeroMat matEq_vcatMat matEq_hcatMat
  transpose_hcatMat transpose_identityMat transpose_zeroMat matMul_blockDiag_vcat matMul_vcat_left)
open RationalLocalLattice (matMul_hcat_blockDiag matMul_hcat_right)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)}

def inclLeft (u v : PTm n) := vcatMat (identityMat u) (zeroMat v u) u v u
def inclRight (u v : PTm n) := vcatMat (zeroMat u v) (identityMat v) u v v

ipra_subst inclLeft [subst_vcatMat,subst_identityMat,subst_zeroMat]
ipra_subst inclRight [subst_vcatMat,subst_identityMat,subst_zeroMat]

theorem transpose_upper (u v : PTm n) :
    Γ ⊢[PRAAx] matEq (transpose (upper u v) u (u+v)) (inclLeft u v) (u+v) u :=
  matEq_trans (transpose_hcatMat (identityMat u) (zeroMat u v) u u v)
    (matEq_vcatMat (transpose_identityMat u) (transpose_zeroMat u v))

theorem transpose_lower (u v : PTm n) :
    Γ ⊢[PRAAx] matEq (transpose (lower u v) v (u+v)) (inclRight u v) (u+v) v :=
  matEq_trans (transpose_hcatMat (zeroMat v u) (identityMat v) v u v)
    (matEq_vcatMat (transpose_zeroMat v u) (transpose_identityMat v))

theorem upper_inclLeft (u v : PTm n) :
    Γ ⊢[PRAAx] matEq (matMul (upper u v) (inclLeft u v) u (u+v) u) (identityMat u) u u :=
  top (identityMat u) (zeroMat v u) u v u

theorem lower_inclRight (u v : PTm n) :
    Γ ⊢[PRAAx] matEq (matMul (lower u v) (inclRight u v) v (u+v) v) (identityMat v) v v :=
  bot (zeroMat u v) (identityMat v) u v v

theorem upper_inclRight (u v : PTm n) :
    Γ ⊢[PRAAx] matEq (matMul (upper u v) (inclRight u v) u (u+v) v) (zeroMat u v) u v :=
  top (zeroMat u v) (identityMat v) u v v

theorem lower_inclLeft (u v : PTm n) :
    Γ ⊢[PRAAx] matEq (matMul (lower u v) (inclLeft u v) v (u+v) u) (zeroMat v u) v u :=
  bot (identityMat u) (zeroMat v u) u v u

theorem blockDiag_inclLeft (A B u v : PTm n) :
    Γ ⊢[PRAAx] matEq (matMul (blockDiagMat A B u v) (inclLeft u v) (u+v) (u+v) u)
      (matMul (inclLeft u v) A (u+v) u u) (u+v) u := by
  unfold inclLeft
  refine matEq_trans (matMul_blockDiag_vcat A B _ _ u v u)
    (matEq_trans (matEq_vcatMat ?_ ?_) (matEq_symm (matMul_vcat_left _ _ A u v u u)))
  all_goals ipra_mat_expr

theorem blockDiag_inclRight (A B u v : PTm n) :
    Γ ⊢[PRAAx] matEq (matMul (blockDiagMat A B u v) (inclRight u v) (u+v) (u+v) v)
      (matMul (inclRight u v) B (u+v) v v) (u+v) v := by
  unfold inclRight
  refine matEq_trans (matMul_blockDiag_vcat A B _ _ u v v)
    (matEq_trans (matEq_vcatMat ?_ ?_) (matEq_symm (matMul_vcat_left _ _ B u v v v)))
  all_goals ipra_mat_expr

theorem upper_blockDiag (A B u v : PTm n) :
    Γ ⊢[PRAAx] matEq (matMul (upper u v) (blockDiagMat A B u v) u (u+v) (u+v))
      (matMul A (upper u v) u u (u+v)) u (u+v) := by
  unfold upper
  refine matEq_trans (matMul_hcat_blockDiag _ _ A B u u v)
    (matEq_trans (matEq_hcatMat ?_ ?_) (matEq_symm (matMul_hcat_right A _ _ u u u v)))
  all_goals ipra_mat_expr

theorem lower_blockDiag (A B u v : PTm n) :
    Γ ⊢[PRAAx] matEq (matMul (lower u v) (blockDiagMat A B u v) v (u+v) (u+v))
      (matMul B (lower u v) v v (u+v)) v (u+v) := by
  unfold lower
  refine matEq_trans (matMul_hcat_blockDiag _ _ A B v u v)
    (matEq_trans (matEq_hcatMat ?_ ?_) (matEq_symm (matMul_hcat_right B _ _ v v u v)))
  all_goals ipra_mat_expr

#print axioms transpose_upper
#print axioms transpose_lower
#print axioms upper_inclLeft
#print axioms lower_inclRight
#print axioms upper_inclRight
#print axioms lower_inclLeft
#print axioms blockDiag_inclLeft
#print axioms blockDiag_inclRight
#print axioms upper_blockDiag
#print axioms lower_blockDiag

end LeanProofs.IPRA.Analysis.RationalEqualizerTrace
