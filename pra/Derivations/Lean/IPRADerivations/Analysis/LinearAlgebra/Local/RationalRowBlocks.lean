import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIntegralInverse

/-! # Acting on the middle block of a row of matrices -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalRowBlocks

open_ipra
open RationalBlockMatrices (blockDiagMat hcatMat subst_blockDiagMat)
open RationalBlockTriangular (matEq_hcatMat)
open RationalIntegralBlocks (inversePair block_pair identity_pair)
open RationalLocalLattice (matMul_hcat_blockDiag)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {A B T V b q : PTm n}

def extend (T p q r : PTm n) :=
  blockDiagMat (blockDiagMat (identityMat p) T p q) (identityMat r) (p+q) r

ipra_subst extend [subst_blockDiagMat,subst_identityMat]

theorem extend_pair (p r : PTm n) (h : Γ ⊢[PRAAx] inversePair T V q) :
    Γ ⊢[PRAAx] inversePair (extend T p q r) (extend V p q r) (p+q+r) :=
  block_pair (block_pair (identity_pair p) h) (identity_pair r)

theorem extend_middle (X Y p r : PTm n) (h : Γ ⊢[PRAAx] matEq (matMul A T b q q) B b q) :
    Γ ⊢[PRAAx] matEq
      (matMul (hcatMat (hcatMat X A b p q) Y b (p+q) r) (extend T p q r) b (p+q+r) (p+q+r))
      (hcatMat (hcatMat X B b p q) Y b (p+q) r) b (p+q+r) := by
  have first := matEq_trans (matMul_hcat_blockDiag X A (identityMat p) T b p q)
    (matEq_hcatMat (matMul_id_right X b p) h)
  exact matEq_trans (matMul_hcat_blockDiag _ Y _ (identityMat r) b (p+q) r)
    (matEq_hcatMat first (matMul_id_right Y b r))

#print axioms extend_pair
#print axioms extend_middle

end LeanProofs.IPRA.Analysis.RationalRowBlocks
