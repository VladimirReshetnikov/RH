import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalSaturationProjection

/-! # Extending a split pair of rectangular matrices

Given two splittings and one zero cross product, subtract the other
cross product on the appropriate side to obtain a joint splitting. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 15000

namespace LeanProofs.IPRA.Analysis.RationalFrameIndex

open_ipra
open RationalBlockMatrices (hcatMat vcatMat)
open RationalBlockPartitions (block_rows)
open RationalBlockTriangular (zeroMat matMul_zero_right)
open RationalLocalDefect (matEq_identityMat_blockDiag)
open RationalLocalJacobi (matMul_vcat_hcat_blocks matEq_blocks)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub matMul_sub_left matMul_sub_right matSub_congr_matEq
  matSub_self matSub_zero_right)

variable {n : ℕ} {Γ : List (Fm PTm n)} {X Y Z W d l a : PTm n}

theorem join_inverse
    (xy : Γ ⊢[PRAAx] matEq (matMul X Y l d l) (identityMat l) l l)
    (xz : Γ ⊢[PRAAx] matEq (matMul X Z l d a) (zeroMat l a) l a)
    (wy : Γ ⊢[PRAAx] matEq (matMul W Y a d l) (zeroMat a l) a l)
    (wz : Γ ⊢[PRAAx] matEq (matMul W Z a d a) (identityMat a) a a) :
    Γ ⊢[PRAAx] matEq (matMul (vcatMat X W l a d) (hcatMat Y Z d l a) (l+a) d (l+a))
      (identityMat (l+a)) (l+a) (l+a) :=
  matEq_trans (matMul_vcat_hcat_blocks _ _ _ _ l a d l a)
    (matEq_trans (matEq_blocks xy xz wy wz)
      (matEq_symm (matEq_trans (matEq_identityMat_blockDiag l a) (block_rows _ _ l a))))

theorem kill_remove (Z a : PTm n)
    (xy : Γ ⊢[PRAAx] matEq (matMul X Y l d l) (identityMat l) l l) :
    Γ ⊢[PRAAx] matEq (matMul X (removeColumns Z Y X d a l) l d a) (zeroMat l a) l a := by
  let T := matMul X Z l d a
  have back := matEq_trans (matEq_symm (matMul_assoc X Y T l d l a))
    (matEq_trans (matMul_congr_left T _ _ _ xy) (matMul_id_left T l a))
  exact matEq_trans (matMul_sub_right _ _ _ l d a)
    (matEq_trans (matSub_congr_matEq (matEq_refl T l a) back) (matSub_self T l a))

theorem join_section
    (xy : Γ ⊢[PRAAx] matEq (matMul X Y l d l) (identityMat l) l l)
    (wy : Γ ⊢[PRAAx] matEq (matMul W Y a d l) (zeroMat a l) a l)
    (wz : Γ ⊢[PRAAx] matEq (matMul W Z a d a) (identityMat a) a a) :
    Γ ⊢[PRAAx] matEq (matMul (vcatMat X W l a d)
      (hcatMat Y (removeColumns Z Y X d a l) d l a) (l+a) d (l+a))
      (identityMat (l+a)) (l+a) (l+a) :=
  join_inverse xy (kill_remove Z a xy) wy (matEq_trans (read_remove Z X a wy) wz)

def extendReader (X Y W d l a : PTm n) :=
  vcatMat X (matSub W (matMul (matMul W Y a d l) X a l d) a d) l a d

theorem join_reader
    (xy : Γ ⊢[PRAAx] matEq (matMul X Y l d l) (identityMat l) l l)
    (xz : Γ ⊢[PRAAx] matEq (matMul X Z l d a) (zeroMat l a) l a)
    (wz : Γ ⊢[PRAAx] matEq (matMul W Z a d a) (identityMat a) a a) :
    Γ ⊢[PRAAx] matEq (matMul (extendReader X Y W d l a) (hcatMat Y Z d l a) (l+a) d (l+a))
      (identityMat (l+a)) (l+a) (l+a) := by
  let T := matMul W Y a d l
  refine join_inverse xy xz ?_ ?_
  · have back := matEq_trans (matMul_assoc T X Y a l d l)
      (matEq_trans (matMul_congr_right T _ _ _ xy) (matMul_id_right T a l))
    exact matEq_trans (matMul_sub_left _ _ _ a d l)
      (matEq_trans (matSub_congr_matEq (matEq_refl T a l) back) (matSub_self T a l))
  have zero := matEq_trans (matMul_assoc T X Z a l d a)
    (matEq_trans (matMul_congr_right T _ _ _ xz) (matMul_zero_right _ _ _ _))
  exact matEq_trans (matMul_sub_left _ _ _ a d a)
    (matEq_trans (matSub_congr_matEq wz zero) (matSub_zero_right _ _ _))

#print axioms join_section
#print axioms join_reader

end LeanProofs.IPRA.Analysis.RationalFrameIndex
