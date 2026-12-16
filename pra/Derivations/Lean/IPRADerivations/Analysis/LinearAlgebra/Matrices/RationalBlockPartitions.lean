import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLocalExceptional

/-! # Row projections and rectangular block assembly -/

set_option autoImplicit false
set_option maxHeartbeats 560000

namespace LeanProofs.IPRA.Analysis.RationalBlockPartitions

open_ipra
open RationalBlockMatrices (blockDiagMat hcatMat vcatMat subst_hcatMat)
open RationalBlockTriangular (zeroMat subst_zeroMat matEq_hcatMat matEq_vcatMat matAdd_zero_left
  matAdd_zero_right matAdd_congr_matEq matMul_zero_left matMul_zero_right matMul_hcat_vcat
  matMul_vcat_left)
open RationalLocalDefect (matEq_identityMat_blockDiag)
open RationalLocalLattice (matMul_hcat_right matMul_hcat_blockDiag)
open RationalMatrixAlgebra
open private matEq_vcat_hcat_id_blockDiag from
  IPRADerivations.Analysis.LinearAlgebra.Local.RationalLocalExceptional

variable {n : ℕ} {Γ : List (Fm PTm n)}

def upper (a b : PTm n) := hcatMat (identityMat a) (zeroMat a b) a a b
def lower (a b : PTm n) := hcatMat (zeroMat b a) (identityMat b) b a b

ipra_subst upper [subst_hcatMat,subst_identityMat,subst_zeroMat]
ipra_subst lower [subst_hcatMat,subst_identityMat,subst_zeroMat]

theorem top (A B a b m : PTm n) :
    Γ ⊢[PRAAx] matEq (matMul (upper a b) (vcatMat A B a b m) a (a+b) m) A a m :=
  matEq_trans (matMul_hcat_vcat _ _ A B a a b m)
    (matEq_trans (matAdd_congr_matEq (matMul_id_left A a m) (matMul_zero_left a b m B))
      (matAdd_zero_right A a m))

theorem bot (A B a b m : PTm n) :
    Γ ⊢[PRAAx] matEq (matMul (lower a b) (vcatMat A B a b m) b (a+b) m) B b m :=
  matEq_trans (matMul_hcat_vcat _ _ A B b a b m)
    (matEq_trans (matAdd_congr_matEq (matMul_zero_left b a m A) (matMul_id_left B b m))
      (matAdd_zero_left B b m))

/-- Recover a matrix from the two coordinate projections of its rows. -/
theorem split_rows (X p q r : PTm n) :
    let U := upper p q
    let V := lower p q
    Γ ⊢[PRAAx] matEq X (vcatMat (matMul U X p (p+q) r) (matMul V X q (p+q) r) p q r) (p+q) r := by
  have unit := matEq_trans (matEq_identityMat_blockDiag (Γ := Γ) p q)
    (matEq_symm (matEq_vcat_hcat_id_blockDiag p q))
  exact matEq_trans (matEq_symm (matMul_id_left X (p+q) r))
    (matEq_trans (matMul_congr_left X (p+q) (p+q) r unit) (matMul_vcat_left _ _ X p q _ r))

theorem block_rows (A B p q : PTm n) :
    Γ ⊢[PRAAx] matEq (blockDiagMat A B p q)
      (vcatMat (hcatMat A (zeroMat p q) p p q) (hcatMat (zeroMat q p) B q p q) p q (p+q))
      (p+q) (p+q) := by
  refine matEq_trans (split_rows _ p q _) (matEq_vcatMat ?_ ?_)
  · exact matEq_trans (matMul_hcat_blockDiag _ _ A B p p q)
      (matEq_hcatMat (matMul_id_left A p p) (matMul_zero_left p q q B))
  exact matEq_trans (matMul_hcat_blockDiag _ _ A B q p q)
    (matEq_hcatMat (matMul_zero_left q p p A) (matMul_id_left B q q))

theorem interchange (A B C D p q r s : PTm n) :
    Γ ⊢[PRAAx] matEq (hcatMat (vcatMat A C p q r) (vcatMat B D p q s) (p+q) r s)
      (vcatMat (hcatMat A B p r s) (hcatMat C D q r s) p q (r+s)) (p+q) (r+s) := by
  refine matEq_trans (split_rows _ p q _) (matEq_vcatMat ?_ ?_)
  · exact matEq_trans (matMul_hcat_right _ _ _ p _ r s) (matEq_hcatMat (top A C p q r) (top B D p q s))
  exact matEq_trans (matMul_hcat_right _ _ _ q _ r s) (matEq_hcatMat (bot A C p q r) (bot B D p q s))

#print axioms top
#print axioms bot
#print axioms block_rows
#print axioms interchange

end LeanProofs.IPRA.Analysis.RationalBlockPartitions
