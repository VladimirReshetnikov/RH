import IPRADerivations.Core.InductTactics
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPositiveDefiniteInverse
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixDistributivity
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixProducts
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixTranspose

/-! # Comparing columns modulo the rows of an annihilator

If S kills a symmetric matrix P, then adding linear combinations
of the rows of S to any set of columns leaves their images under
P unchanged. Both the test and the column family may be rectangular. -/

set_option autoImplicit false
set_option maxHeartbeats 480000

namespace LeanProofs.IPRA.Analysis.RationalMatrixAlgebra

open_ipra
open GaussianRationalRowIndependence (transpose subst_transpose)
open RationalBlockTriangular (matAdd matAdd_zero_right matAdd_congr_matEq subst_matAdd
  zeroMat matMul_zero_left transpose_zeroMat)
open RationalMatrixDistributivity (matMul_add_right)
open RationalMatrixTranspose (transpose_matMul transpose_congr_matEq)
open RationalPositiveDefiniteInverse (symmetric_to_matEq_transpose)
open RationalSymmetricFactorization (symmetric)

variable {n : ℕ} {Γ : List (Fm PTm n)} {P S N k X Y Z r : PTm n}

/-- Each column difference is exhibited as a linear combination of test rows. -/
def differByRows (S X Y Z k N r : PTm n) :=
  matEq X (matAdd Y (matMul (transpose S k N) Z N k r) N r) N r

ipra_subst differByRows [subst_matEq,subst_matAdd,subst_matMul,subst_transpose]

theorem kill_rows (sym : Γ ⊢[PRAAx] symmetric P N)
    (kill : Γ ⊢[PRAAx] matEq (matMul S P k N N) (zeroMat k N) k N) :
    Γ ⊢[PRAAx] matEq (matMul P (transpose S k N) N N k) (zeroMat N k) N k :=
  ipra_chain matEq_trans [
    matMul_congr_left _ N N k (matEq_symm (symmetric_to_matEq_transpose sym)),
    matEq_symm (transpose_matMul S P k N N), transpose_congr_matEq kill, transpose_zeroMat k N]

theorem same_image_of_rows (sym : Γ ⊢[PRAAx] symmetric P N)
    (kill : Γ ⊢[PRAAx] matEq (matMul S P k N N) (zeroMat k N) k N)
    (h : Γ ⊢[PRAAx] differByRows S X Y Z k N r) :
    Γ ⊢[PRAAx] matEq (matMul P X N N r) (matMul P Y N N r) N r := by
  have a := matEq_trans (matMul_replace_left Z r (kill_rows sym kill)) (matMul_zero_left _ _ _ _)
  exact ipra_chain matEq_trans [matMul_congr_right P N N r h, matMul_add_right _ _ _ _ _ _,
    matAdd_congr_matEq (matEq_refl _ _ _) a, matAdd_zero_right _ _ _]

def sameModuloRows (S X Y k N r : PTm n) :=
  Fm.ex (differByRows (Syn.shift S) (Syn.shift X) (Syn.shift Y) (var 0)
    (Syn.shift k) (Syn.shift N) (Syn.shift r))

ipra_subst sameModuloRows [Syn.subst_shift,Syn.shift_subst,subst_differByRows]

theorem sameModuloRows_intro (h : Γ ⊢[PRAAx] differByRows S X Y Z k N r) :
    Γ ⊢[PRAAx] sameModuloRows S X Y k N r := by
  refine .exI Z ?_
  simpa only [subst_differByRows,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift] using h

theorem same_image_mod_rows (sym : Γ ⊢[PRAAx] symmetric P N)
    (kill : Γ ⊢[PRAAx] matEq (matMul S P k N N) (zeroMat k N) k N)
    (h : Γ ⊢[PRAAx] sameModuloRows S X Y k N r) :
    Γ ⊢[PRAAx] matEq (matMul P X N N r) (matMul P Y N N r) N r := by
  ipra_obtain diff := h with [sym,kill] using [subst_differByRows,subst_matEq,subst_matMul,
    RationalBlockTriangular.subst_zeroMat,RationalSymmetricFactorization.subst_symmetric]
  exact same_image_of_rows sym kill diff

#print axioms same_image_mod_rows
#print axioms kill_rows
#print axioms same_image_of_rows

end LeanProofs.IPRA.Analysis.RationalMatrixAlgebra
