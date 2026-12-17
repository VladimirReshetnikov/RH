import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalRetractedPairing
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalFlagBlocks

/-! # Extend orthogonality through a common tail

The correction in the first columns is immaterial if those columns
already pair to zero. Orthogonality to the other list then gives
orthogonality to all columns. The form may be asymmetric. -/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.Analysis.RationalBorderMetric

open_ipra
open GaussianRationalRowIndependence (transpose)
open RationalBlockTriangular (zeroMat matMul_zero_right matMul_zero_left transpose_zeroMat)
open RationalBorderedColumns (initial tailBlock recover_initial first_columns)
open RationalLocalOptimalCarry (transpose_transpose transpose_congr_matEq transpose_matMul)
open RationalMatrixAlgebra
open RationalTailSystem (solvable solve subst_solvable)
open private matEq_subMat_zero_id from IPRADerivations.Analysis.LinearAlgebra.Local.RationalLocalDefect

variable {n : ℕ} {Γ : List (Fm PTm n)} {G F B V U P X d j k w r m : PTm n}

private theorem transpose_vanish
    (nil : Γ ⊢[PRAAx] matEq (matMul (transpose X w r) P r w m) (zeroMat r m) r m) :
    Γ ⊢[PRAAx] matEq (matMul (transpose P w m) X m w r) (zeroMat m r) m r := by
  have swap := transpose_matMul (Γ := Γ) (transpose X w r) P r w m
  exact matEq_trans (matMul_congr_right _ m w r (matEq_symm (transpose_transpose X w r)))
    (matEq_trans (matEq_symm swap) (matEq_trans (transpose_congr_matEq nil) (transpose_zeroMat r m)))

theorem zero_of_tail_rows
    (head : Γ ⊢[PRAAx] matEq (matMul (transpose (initial j k) (j+k) j) P j (j+k) m)
      (zeroMat j m) j m)
    (tail : Γ ⊢[PRAAx] matEq (matMul (transpose (tailBlock U j k) (j+k) k) P k (j+k) m)
      (zeroMat k m) k m) :
    Γ ⊢[PRAAx] matEq P (zeroMat (j+k) m) (j+k) m := by
  have eq := matEq_trans (matEq_symm (recover_initial (transpose_vanish tail)))
    (matEq_trans (matMul_congr_left _ _ _ _ (transpose_vanish head)) (matMul_zero_left _ _ _ _))
  exact matEq_trans (matEq_symm (transpose_transpose P (j+k) m))
    (matEq_trans (transpose_congr_matEq eq) (transpose_zeroMat m (j+k)))

theorem tail_perp (size : Γ ⊢[PRAAx] j+k ≐ w)
    (span : Γ ⊢[PRAAx] solvable F B d j k w)
    (head : Γ ⊢[PRAAx] matEq (cross G F V d j m) (zeroMat j m) j m)
    (other : Γ ⊢[PRAAx] matEq (cross G B V d w m) (zeroMat w m) w m) :
    Γ ⊢[PRAAx] matEq (cross G F V d w m) (zeroMat w m) w m := by
  have eq := solve span
  have top := matEq_trans (first_columns (Γ := Γ) F d j k) (matEq_subMat_zero_id F d j)
  have nil := matEq_trans (cross_on_span G V m (matEq_symm eq))
    (matEq_trans (matMul_congr_right _ _ _ _ other) (matMul_zero_right _ _ _ _))
  have bottom := cross_on_span G V m (matEq_refl (Γ := Γ)
    (matMul F (tailBlock (RationalTailSystem.prefixRows F B d j k w) j k) d (j+k) k) d k)
  ipra_rw [← size] using [subst_matEq,subst_cross,RationalBlockTriangular.subst_zeroMat]
  exact zero_of_tail_rows (matEq_trans (matEq_symm (cross_on_span G V m top)) head)
    (matEq_trans (matEq_symm bottom) nil)

#print axioms zero_of_tail_rows
#print axioms tail_perp

end LeanProofs.IPRA.Analysis.RationalBorderMetric
