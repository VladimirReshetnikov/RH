import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalKernelColumns
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockProducts
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalBorderPairing
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalImageDirectSum

/-! # Initial columns span two lists with prescribed tails in the kernel -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 15000

namespace LeanProofs.IPRA.Analysis.RationalBorderedColumns

open_ipra
open RationalBlockMatrices (hcatMat vcatMat subMat)
open RationalBlockPartitions (product_row)
open RationalBlockTriangular (matNeg zeroMat matEq_hcatMat matMul_zero_right
  matAdd_congr_matEq matAdd_zero_right matAdd_zero_left)
open RationalBorderPairing (hcat_zero)
open RationalImageIntersection (directSum)
open RationalIntegralProjection (factor_of_kernel_tail)
open RationalLocalDefect (matEq_hcat_subMat matEq_subMat matEq_subMat_hcat_left matEq_subMat_hcat_right)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {A B P U V d j k r s : PTm n}

theorem hcat_direct (A B X Y d m n' r s : PTm n) :
    Γ ⊢[PRAAx] matEq (matMul (hcatMat A B d m n') (directSum X Y m n' r s) d (m+n') (r+s))
      (hcatMat (matMul A X d m r) (matMul B Y d n' s) d r s) d (r+s) := by
  refine matEq_trans (product_row _ _ _ _ _ _ d m n' r s) (matEq_hcatMat ?_ ?_)
  · exact matEq_trans (matAdd_congr_matEq (matEq_refl _ d r) (matMul_zero_right _ _ _ _))
      (matAdd_zero_right _ _ _)
  exact matEq_trans (matAdd_congr_matEq (matMul_zero_right _ _ _ _) (matEq_refl _ d s))
    (matAdd_zero_left _ _ _)

theorem hcat_vanish (ker : Γ ⊢[PRAAx] matEq (hcatMat A B d r s) (zeroMat d (r+s)) d (r+s)) :
    Γ ⊢[PRAAx] matEq A (zeroMat d r) d r ⋏ matEq B (zeroMat d s) d s := by
  have eq := matEq_trans ker (matEq_symm (hcat_zero d r s))
  have hd := le_congr (Γ := Γ) (zero_add d).eqSymm (.eqRefl _) (le_refl d)
  have hr := le_congr (Γ := Γ) (zero_add r).eqSymm (.eqRefl _) (le_add_right r s)
  exact .andI (matEq_trans (matEq_symm (matEq_subMat_hcat_left _ _ _ _ _))
    (matEq_trans (matEq_subMat hd hr eq) (matEq_subMat_hcat_left _ _ _ _ _)))
    (matEq_trans (matEq_symm (matEq_subMat_hcat_right _ _ _ _ _))
      (matEq_trans (matEq_subMat hd (le_refl (r+s)) eq) (matEq_subMat_hcat_right _ _ _ _ _)))

def tailBlock (U j k : PTm n) := vcatMat U (identityMat k) j k k

def recoverBlock (U j k : PTm n) := hcatMat (identityMat j) (matNeg U j k) j j k

theorem recover_initial (ker : Γ ⊢[PRAAx] matEq (matMul P (tailBlock U j k) d (j+k) k)
    (zeroMat d k) d k) :
    Γ ⊢[PRAAx] matEq (matMul (matMul P (initial j k) d (j+k) j)
      (recoverBlock U j k) d j (j+k)) P d (j+k) :=
  matEq_trans (matMul_congr_left _ _ _ _ (first_columns P d j k)) (factor_of_kernel_tail ker)

theorem recover_lists (ker : Γ ⊢[PRAAx] matEq (matMul P
    (directSum (tailBlock U j k) (tailBlock V r s) (j+k) (r+s) k s)
    d (j+k+(r+s)) (k+s)) (zeroMat d (k+s)) d (k+s)) :
    let I := directSum (initial j k) (initial r s) (j+k) (r+s) j r
    let Z := directSum (recoverBlock U j k) (recoverBlock V r s) j r (j+k) (r+s)
    Γ ⊢[PRAAx] matEq (matMul (matMul P I d (j+k+(r+s)) (j+r))
      Z d (j+r) (j+k+(r+s))) P d (j+k+(r+s)) := by
  intro I Z
  have split := matEq_hcat_subMat (Γ := Γ) P d (j+k) (r+s)
  have both (X Y a b : PTm n) := matEq_trans (matMul_congr_left
    (directSum X Y (j+k) (r+s) a b) _ _ _ split) (hcat_direct _ _ X Y d _ _ a b)
  have zero := hcat_vanish (matEq_trans (matEq_symm
    (both (tailBlock U j k) (tailBlock V r s) k s)) ker)
  have sel := both (initial j k) (initial r s) j r
  exact matEq_trans (matMul_congr_left Z _ _ _ sel)
    (matEq_trans (hcat_direct _ _ _ _ d j r (j+k) (r+s))
      (matEq_trans (matEq_hcatMat (recover_initial zero.andE₁) (recover_initial zero.andE₂))
        (matEq_symm split)))

#print axioms hcat_vanish
#print axioms recover_lists

end LeanProofs.IPRA.Analysis.RationalBorderedColumns
