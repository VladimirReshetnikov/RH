import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixDecomposition
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTailSelection

/-! # Solve a matrix equation with a prescribed identity block

For A = [P Q] the equation A [U; I] = B X is solvable precisely when
the columns of Q belong to the image of [B -P]. The inner inverse
computes both X and U even when the latter matrix has dependent columns. -/

set_option autoImplicit false
set_option maxHeartbeats 560000

namespace LeanProofs.IPRA.Analysis.RationalTailSystem

open_ipra
open RationalBlockMatrices (hcatMat vcatMat subMat)
open RationalBlockPartitions (upper lower split_rows)
open RationalBlockTriangular (matAdd matNeg matAdd_congr_matEq matAdd_comm matAdd_assoc
  matMul_hcat_vcat matAdd_neg_cancel matAdd_zero_right)
open RationalBorderedColumns (tailBlock)
open RationalInnerInverse (coordinates inImage of_factor)
open RationalLocalDefect (matEq_hcat_subMat)
open RationalLocalExceptional (matMul_neg_left)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub matSub_congr_matEq matAdd_sub_cancel)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {A B U X d j k r : PTm n}

def system (A B d j r : PTm n) :=
  hcatMat B (matNeg (subMat A zero zero d j) d j) d r j

def solvable (A B d j k r : PTm n) :=
  inImage (system A B d j r) (subMat A zero j d k) d (r+j) k

def solution (A B d j k r : PTm n) :=
  coordinates (system A B d j r) (subMat A zero j d k) d (r+j) k

def coefficients (A B d j k r : PTm n) :=
  matMul (upper r j) (solution A B d j k r) r (r+j) k

def prefixRows (A B d j k r : PTm n) :=
  matMul (lower r j) (solution A B d j k r) j (r+j) k

private theorem expand (A U d j k : PTm n) :
    Γ ⊢[PRAAx] matEq (matMul A (tailBlock U j k) d (j+k) k)
      (matAdd (subMat A zero j d k) (matMul (subMat A zero zero d j) U d j k) d k) d k := by
  refine matEq_trans (matMul_congr_left _ _ _ _ (matEq_hcat_subMat A d j k)) ?_
  exact matEq_trans (matMul_hcat_vcat _ _ U (identityMat k) d j k k)
    (matEq_trans (matAdd_congr_matEq (matEq_refl _ _ _) (matMul_id_right _ _ _))
      (matAdd_comm _ _ _ _))

private theorem product (A B X U d j k r : PTm n) :
    Γ ⊢[PRAAx] matEq (matMul (system A B d j r) (vcatMat X U r j k) d (r+j) k)
      (matSub (matMul B X d r k) (matMul (subMat A zero zero d j) U d j k) d k) d k :=
  matEq_trans (matMul_hcat_vcat _ _ X U d r j k)
    (matAdd_congr_matEq (matEq_refl _ _ _) (matMul_neg_left _ _ _ _ _))

theorem necessary
    (eq : Γ ⊢[PRAAx] matEq (matMul A (tailBlock U j k) d (j+k) k) (matMul B X d r k) d k) :
    Γ ⊢[PRAAx] solvable A B d j k r := by
  let Q := subMat A zero j d k
  let Y := matMul (subMat A zero zero d j) U d j k
  have sum := matEq_trans (matEq_symm eq) (expand A U d j k)
  have cancel : Γ ⊢[PRAAx] matEq (matSub (matAdd Q Y d k) Y d k) Q d k :=
    matEq_trans (matAdd_assoc _ _ _ _ _) (matEq_trans
      (matAdd_congr_matEq (matEq_refl _ _ _) (matAdd_neg_cancel _ _ _)) (matAdd_zero_right _ _ _))
  exact of_factor (matEq_symm (matEq_trans (product A B X U d j k r)
    (matEq_trans (matSub_congr_matEq sum (matEq_refl _ _ _)) cancel)))

theorem solve (ok : Γ ⊢[PRAAx] solvable A B d j k r) :
    Γ ⊢[PRAAx] matEq (matMul A (tailBlock (prefixRows A B d j k r) j k) d (j+k) k)
      (matMul B (coefficients A B d j k r) d r k) d k := by
  let X := coefficients A B d j k r
  let U := prefixRows A B d j k r
  have sub := matEq_trans ok (matEq_trans
    (matMul_congr_right _ _ _ _ (split_rows (solution A B d j k r) r j k))
    (product A B X U d j k r))
  exact matEq_trans (expand A U d j k) (matEq_trans
    (matAdd_congr_matEq sub (matEq_refl _ _ _)) (matAdd_sub_cancel _ _ _ _))

#print axioms necessary
#print axioms solve

end LeanProofs.IPRA.Analysis.RationalTailSystem
