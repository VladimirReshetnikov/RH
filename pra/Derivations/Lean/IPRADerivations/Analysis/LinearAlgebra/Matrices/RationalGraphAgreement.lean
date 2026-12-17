import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalGraphKernel

/-! # Transfer agreement to the graph of a row map

After adjoining the values of L, the leading block reads L exactly
on the kernel, including after imposing further linear tests. -/

set_option autoImplicit false
set_option maxHeartbeats 750000

namespace LeanProofs.IPRA.Analysis.RationalGraphKernel

open_ipra
open RationalBlockMatrices (hcatMat vcatMat)
open RationalBlockPartitions (upper lower split_rows)
open RationalBlockRank (stack_zero unstack_zero)
open RationalBlockTriangular (zeroMat matMul_hcat_vcat matAdd_congr_matEq matMul_zero_left
  matAdd_zero_right)
open RationalInnerInverse (agrees kernel kernel_zero on_kernel)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {Q L K a m d w E D R b e G W Y j t : PTm n}

theorem pad_product (E D K e b m d w : PTm n) :
    let V := matMul (lower m d) K d (m+d) w
    Γ ⊢[PRAAx] matEq (matMul (matMul E (pad D b m d) e b (m+d)) K e (m+d) w)
      (matMul (matMul E D e b d) V e d w) e w := by
  intro V
  exact matEq_trans (matMul_assoc E _ K e b _ w)
    (matEq_trans (matMul_congr_right E e b w (pad_mul D K b m d w))
      (matEq_symm (matMul_assoc E D V e b d w)))

theorem pad_test (L m : PTm n)
    (ok : Γ ⊢[PRAAx] agrees (matMul E D e b d) R Q e a d) :
    Γ ⊢[PRAAx] agrees (matMul E (pad D b m d) e b (m+d)) (pad R e m d)
      (system Q L a m d) e (m+a) (m+d) := by
  let K := kernel (system Q L a m d) (m+a) (m+d)
  have parts := read_graph (Γ := Γ) (kernel_zero (system Q L a m d) (m+a) (m+d))
  exact matEq_trans (pad_product E D K e b m d (m+d))
    (matEq_trans (on_kernel ok parts.andE₂) (matEq_symm (pad_mul R K e m d (m+d))))

def tested (Q L E D a e b m d : PTm n) :=
  vcatMat (system Q L a m d) (matMul E (pad D b m d) e b (m+d)) (m+a) e (m+d)

theorem read_tested (ker : Γ ⊢[PRAAx] matEq (matMul (tested Q L E D a e b m d) K
    (m+a+e) (m+d) w) (zeroMat (m+a+e) w) (m+a+e) w) :
    let V := matMul (lower m d) K d (m+d) w
    Γ ⊢[PRAAx] matEq (matMul (upper m d) K m (m+d) w) (matMul L V m d w) m w ⋏
      matEq (matMul (vcatMat Q (matMul E D e b d) a e d) V (a+e) d w) (zeroMat (a+e) w) (a+e) w := by
  intro V
  have parts := unstack_zero ker
  have rows := read_graph parts.andE₁
  exact .andI rows.andE₁ (stack_zero rows.andE₂
    (matEq_trans (matEq_symm (pad_product E D K e b m d w)) parts.andE₂))

theorem leading_block (ok : Γ ⊢[PRAAx] agrees (matMul G W t j d) (matMul Y L t m d)
    (vcatMat Q (matMul E D e b d) a e d) t (a+e) d) :
    Γ ⊢[PRAAx] agrees (matMul G (pad W j m d) t j (m+d)) (hcatMat Y (zeroMat t d) t m d)
      (tested Q L E D a e b m d) t (m+a+e) (m+d) := by
  let T := tested Q L E D a e b m d
  let K := kernel T (m+a+e) (m+d)
  let V := matMul (lower m d) K d (m+d) (m+d)
  have rows := read_tested (Γ := Γ) (kernel_zero T (m+a+e) (m+d))
  refine matEq_trans (pad_product G W K t j m d (m+d)) (matEq_trans (on_kernel ok rows.andE₂) ?_)
  refine matEq_trans (matMul_assoc Y L V t m d (m+d)) (matEq_symm ?_)
  exact matEq_trans (matMul_congr_right _ _ _ _ (split_rows K m d (m+d)))
    (matEq_trans (matMul_hcat_vcat _ _ _ _ t m d (m+d))
      (matEq_trans (matAdd_congr_matEq (matMul_congr_right Y t m (m+d) rows.andE₁)
        (matMul_zero_left _ _ _ _)) (matAdd_zero_right _ t (m+d))))

#print axioms pad_test
#print axioms read_tested
#print axioms leading_block

end LeanProofs.IPRA.Analysis.RationalGraphKernel
