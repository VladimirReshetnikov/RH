import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianRealBasis
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalFourCopyIsometry

/-! # An exact Gaussian isometry onto four interleaved copies of a rational projector -/

set_option autoImplicit false
set_option maxHeartbeats 450000

namespace LeanProofs.IPRA.Analysis.GaussianMatrixEnergy

open_ipra
open RationalIndependentColumns (idempotent selectedRank)
open RationalKroneckerProduct (matKron)
open RationalMatrixAlgebra (identityMat subst_identityMat)
open RationalOrthogonalBasis (subst_absorbRank)
open RationalQuaternion (fourColumns subst_fourColumns four_columns)
open RationalRowSpanGaussianEmbedding (matrix subst_matrix)
open RationalSymmetricFactorization (symmetric)

variable {n : ℕ} {Γ : List (Fm PTm n)} {K m : PTm n}

def fourWidth (K m : PTm n) := selectedRank (identityMat m) K m m*num 4

def fourBasis (K m : PTm n) := matrix (fourColumns K m) (m*num 4) (fourWidth K m)

ipra_subst fourWidth [selectedRank,subst_absorbRank,subst_identityMat]
ipra_subst fourBasis [subst_matrix,subst_fourColumns,subst_fourWidth]

theorem four_basis (hs : Γ ⊢[PRAAx] symmetric K m) (hi : Γ ⊢[PRAAx] idempotent K m) :
    let W := fourBasis K m
    let s := fourWidth K m
    Γ ⊢[PRAAx] columnGram W (m*num 4) s ⋏
      rangeKernel W (matKron K (identityMat (num 4)) m m (num 4) (num 4)) (m*num 4) s := by
  have v := four_columns hs hi
  exact .andI (columnGram_of_real v.andE₁) (rangeKernel_of_real v.andE₂)

#print axioms four_basis

end LeanProofs.IPRA.Analysis.GaussianMatrixEnergy
