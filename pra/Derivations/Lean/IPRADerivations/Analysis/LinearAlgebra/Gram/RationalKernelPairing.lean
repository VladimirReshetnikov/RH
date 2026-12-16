import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalKernelGram

/-! # Pairings on the kernels of two different systems

On N and Y, the correction Rᵀ L vanishes on the left and K S
vanishes on the right. The ambient dimensions may differ. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalKernelGram

open_ipra
open GaussianRationalRowIndependence (transpose)
open RationalBlockTriangular (matAdd matAdd_congr_matEq matAdd_zero_left matAdd_zero_right
  matMul_zero_left matMul_zero_right transpose_zeroMat zeroMat)
open RationalLocalExceptional (matMul_add_left matMul_add_right)
open RationalLocalOptimalCarry (transpose_matMul transpose_congr_matEq)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem kernel_pairing {B C N Y R S L K d e m r s : PTm n}
    (rn : Γ ⊢[PRAAx] matEq (matMul R N r d m) (zeroMat r m) r m)
    (sy : Γ ⊢[PRAAx] matEq (matMul S Y s e m) (zeroMat s m) s m)
    (eq : Γ ⊢[PRAAx] matEq B (matAdd C (matAdd (matMul (transpose R r d) L d r e)
      (matMul K S d s e) d e) d e) d e) :
    Γ ⊢[PRAAx] matEq (matMul (matMul (transpose N d m) B m d e) Y m e m)
      (matMul (matMul (transpose N d m) C m d e) Y m e m) m m := by
  let T := transpose N d m
  have adj := matEq_trans (matEq_symm (transpose_matMul R N r d m))
    (matEq_trans (transpose_congr_matEq rn) (transpose_zeroMat r m))
  have left := matEq_trans (matEq_symm (matMul_assoc T (transpose R r d) L m d r e))
    (matEq_trans (matMul_congr_left L m r e adj) (matMul_zero_left m r e L))
  have right := matEq_trans (matMul_assoc K S Y d s e m)
    (matEq_trans (matMul_congr_right K d s m sy) (matMul_zero_right d s m K))
  have correction := matEq_trans (matMul_add_right T _ (matMul K S d s e) m d e)
    (matEq_trans (matAdd_congr_matEq left (matEq_refl _ m e)) (matAdd_zero_left _ m e))
  have split := matEq_trans (matMul_congr_right T m d e eq)
    (matEq_trans (matMul_add_right T C _ m d e) (matAdd_congr_matEq (matEq_refl _ m e) correction))
  refine matEq_trans (matMul_congr_left Y m e m split) (matEq_trans (matMul_add_left _ _ Y m e m) ?_)
  refine matEq_trans (matAdd_congr_matEq (matEq_refl _ m m) ?_) (matAdd_zero_right _ m m)
  exact matEq_trans (matMul_assoc T _ Y m d e m)
    (matEq_trans (matMul_congr_right T m d m right) (matMul_zero_right m d m T))

#print axioms kernel_pairing

end LeanProofs.IPRA.Analysis.RationalKernelGram
