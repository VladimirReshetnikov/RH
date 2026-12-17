import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTailSelection
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPairingKernel

/-! # Recover a kernel vector from its last coordinates

A prescribed tail gives a section of the last coordinates on the
kernel. A left inverse on the initial columns proves uniqueness. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 15000

namespace LeanProofs.IPRA.Analysis.RationalBorderedColumns

open_ipra
open RationalBlockPartitions (upper lower split_rows)
open RationalBlockTriangular (zeroMat matMul_hcat_vcat matMul_vcat_left matEq_vcatMat
  matMul_zero_right matAdd_congr_matEq)
open RationalLocalExceptional (matMul_neg_left)
open RationalMatrixAlgebra
open RationalMetricPairing (matEq_of_matSub_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)} {U Z P R j k d m : PTm n}

theorem recover_kernel
    (zero : Γ ⊢[PRAAx] matEq (matMul (recoverBlock U j k) Z j (j+k) m) (zeroMat j m) j m) :
    let V := matMul (lower j k) Z k (j+k) m
    Γ ⊢[PRAAx] matEq (matMul (tailBlock U j k) V (j+k) k m) Z (j+k) m := by
  intro V
  let W := matMul (upper j k) Z j (j+k) m
  have split := split_rows (Γ := Γ) Z j k m
  have diff := matEq_trans (matMul_congr_right (recoverBlock U j k) _ _ _ split)
    (matEq_trans (matMul_hcat_vcat _ _ W V j j k m)
      (matAdd_congr_matEq (matMul_id_left W j m) (matMul_neg_left U V j k m)))
  have top := matEq_of_matSub_zero (matEq_trans (matEq_symm diff) zero)
  exact matEq_trans (matMul_vcat_left _ _ V j k k m)
    (matEq_trans (matEq_vcatMat (matEq_symm top) (matMul_id_left V k m)) (matEq_symm split))

theorem kernel_tail
    (left : Γ ⊢[PRAAx] matEq (matMul R (matMul P (initial j k) d (j+k) j) j d j)
      (identityMat j) j j)
    (tail : Γ ⊢[PRAAx] matEq (matMul P (tailBlock U j k) d (j+k) k) (zeroMat d k) d k)
    (ker : Γ ⊢[PRAAx] matEq (matMul P Z d (j+k) m) (zeroMat d m) d m) :
    let V := matMul (lower j k) Z k (j+k) m
    Γ ⊢[PRAAx] matEq (matMul (tailBlock U j k) V (j+k) k m) Z (j+k) m := by
  let A := matMul P (initial j k) d (j+k) j
  let B := recoverBlock U j k
  have eq := matEq_trans (matEq_symm (matMul_id_left (Γ := Γ) B j (j+k)))
    (matEq_trans (matMul_congr_left B _ _ _ (matEq_symm left))
      (matEq_trans (matMul_assoc R A B j d j (j+k)) (matMul_congr_right R _ _ _ (recover_initial tail))))
  exact recover_kernel (matEq_trans (matMul_congr_left Z _ _ _ eq)
    (matEq_trans (matMul_assoc R P Z j d (j+k) m)
      (matEq_trans (matMul_congr_right R _ _ _ ker) (matMul_zero_right _ _ _ _))))

#print axioms recover_kernel
#print axioms kernel_tail

end LeanProofs.IPRA.Analysis.RationalBorderedColumns
