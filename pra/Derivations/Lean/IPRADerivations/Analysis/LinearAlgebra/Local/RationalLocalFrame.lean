import IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalIdentityFamily
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalSquareTest
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalActionScale
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockBases
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalFullProduct

/-! # Rectangular completion of a local row basis

The top left block holds a scaled local basis. Complete the
other columns by the standard basis and append zero rows. -/

set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 8400

namespace LeanProofs.IPRA.Analysis.RationalFullRankSolver

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalActionScale (full_scale)
open RationalBlockMatrices
open RationalBlockTriangular (zeroMat subst_zeroMat)
open RationalLocalLattice (rowBasis subst_rowBasis row_basis_full matMul_rowEmbedTop_vcat)
open RationalMatrixAlgebra
open RationalMatrixScaling (scaleMat subst_scaleMat)
open RationalPrimeValuation (nonzero)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A p s W M h k l : PTm n}

theorem full_vcat (B t : PTm n) (ha : Γ ⊢[PRAAx] fullColumns A M k) :
    Γ ⊢[PRAAx] fullColumns (vcatMat A B M t k) (M+t) k :=
  full_of_recovery ha (matEq_symm (matMul_rowEmbedTop_vcat A B M t k))

def complete (A k l h : PTm n) :=
  let b := monus l k
  let t := monus h l
  vcatMat (blockDiagMat A (identityMat b) k b) (zeroMat t l) l t l

ipra_subst complete [subst_vcatMat,subst_blockDiagMat,subst_identityMat,subst_zeroMat]

theorem full_complete (hk : Γ ⊢[PRAAx] le k l) (hl : Γ ⊢[PRAAx] le l h)
    (rank : Γ ⊢[PRAAx] fullColumns A k k) :
    Γ ⊢[PRAAx] fullColumns (complete A k l h) h l := by
  have square := full_block_diag rank (identity_full (monus l k))
  ipra_rw [← eq_add_of_le hk] at square using [subst_fullColumns]
  have rect := full_vcat (zeroMat (monus h l) l) (monus h l) square
  ipra_rw [← eq_add_of_le hl] at rect using [subst_fullColumns]
  exact rect

def localFrame (p s W M k l h : PTm n) :=
  complete (scaleMat s (rowBasis p W M k) k k) k l h

ipra_subst localFrame [subst_complete,subst_scaleMat,subst_rowBasis]

theorem full_local_frame (hp : Γ ⊢[PRAAx] prime p) (hs : Γ ⊢[PRAAx] nonzero s)
    (hk : Γ ⊢[PRAAx] le k l) (hl : Γ ⊢[PRAAx] le l h)
    (rank : Γ ⊢[PRAAx] fullColumns W M k) :
    Γ ⊢[PRAAx] fullColumns (localFrame p s W M k l h) h l :=
  full_complete hk hl (full_scale hs (row_basis_full hp rank))

#print axioms full_vcat
#print axioms full_complete
#print axioms full_local_frame

end LeanProofs.IPRA.Analysis.RationalFullRankSolver
