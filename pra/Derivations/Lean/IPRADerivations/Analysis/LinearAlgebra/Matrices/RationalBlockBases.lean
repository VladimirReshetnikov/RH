import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalFullRows
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSquareInverse
import IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalDeterminantFamily

/-!
# Full rational column rank under transpose and block sums

For a square matrix its computed left inverse also works on the right.
For two independent square bases, the block sum of their left inverses
is a left inverse of their block sum. Iterate this construction on a
list of bases using the empty matrix as the initial block.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalFullRankSolver

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianRationalRowIndependence (transpose)
open RationalIndependentColumns (right_of_equal_width)
open RationalBlockMatrices (blockDiagMat subst_blockDiagMat blockDiagMat_mul)
open RationalBlockTriangular (zeroMat subst_zeroMat matEq_blockDiagMat)
open RationalLocalDefect (matEq_identityMat_blockDiag)
open RationalMatrixAlgebra (matEq_symm matEq_trans)
open RationalOrthogonalBasis (matEq_zero_rows)
open RationalDeterminantFamily (regular subst_regular regular_at)

variable {n : ℕ} {Γ : List (Fm PTm n)} {V A B p q X m N s : PTm n}

theorem full_transpose (h : Γ ⊢[PRAAx] fullColumns V s s) :
    Γ ⊢[PRAAx] fullColumns (transpose V s s) s s :=
  full_of_right_inverse (right_of_equal_width (.eqRefl _) (left_inverse _ _ _ h))

theorem full_block_diag (ha : Γ ⊢[PRAAx] fullColumns A p p)
    (hb : Γ ⊢[PRAAx] fullColumns B q q) :
    Γ ⊢[PRAAx] fullColumns (blockDiagMat A B p q) (p+q) (p+q) :=
  full_of_left_inverse (matEq_trans (blockDiagMat_mul _ _ _ _ _ _)
    (matEq_trans (matEq_blockDiagMat (left_inverse _ _ _ ha) (left_inverse _ _ _ hb))
      (matEq_symm (matEq_identityMat_blockDiag p q))))

private def blockStep : PTm 3 :=
  let m := sndT (var 2)
  blockDiagMat (var 1) (entry (fstT (var 2)) (var 0)) (var 0 * m) m

def blockBases (X m N : PTm n) :=
  ap2 (rec2 (zeroMat zero zero) blockStep) N (pairT X m)

ipra_subst blockBases

theorem blockBases_zero (X m : PTm n) :
    Γ ⊢[PRAAx] blockBases X m zero ≐ zeroMat zero zero := by
  simpa [blockBases,subst_zeroMat] using rec2_zero (Γ := Γ) (zeroMat zero zero) blockStep (pairT X m)

theorem blockBases_succ (X m N : PTm n) :
    Γ ⊢[PRAAx] blockBases X m (succ N) ≐ blockDiagMat (blockBases X m N) (entry X N) (N*m) m := by
  refine (rec2_succ (zeroMat zero zero) blockStep N (pairT X m)).eqTrans ?_
  ipra_eval [blockStep,subst_blockDiagMat,subst_entry,blockBases]

theorem full_block_bases (h : Γ ⊢[PRAAx] regular X m N) :
    Γ ⊢[PRAAx] fullColumns (blockBases X m N) (N*m) (N*m) := by
  ipra_induct_upto N using [subst_fullColumns,subst_blockBases]
  · ipra_rw [zero_mul] using [subst_fullColumns]
    exact full_of_left_inverse (R := zeroMat zero zero) (matEq_zero_rows _ _ _)
  · ipra_step [ih,hi] with [h] using [subst_regular,subst_fullColumns,subst_blockBases]
    ipra_rw [blockBases_succ,succ_mul] using [subst_fullColumns]
    exact full_block_diag ih (regular_at h hi)

#print axioms full_transpose
#print axioms full_block_bases

end LeanProofs.IPRA.Analysis.RationalFullRankSolver
