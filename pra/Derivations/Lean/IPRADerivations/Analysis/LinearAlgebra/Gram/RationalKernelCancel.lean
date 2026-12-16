import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPositiveDefiniteInverse

/-! # Right cancellation and changes of basis on constraint rows -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalKernelProduct

open_ipra
open RationalMatrixAlgebra
open RationalPositiveDefiniteInverse (ratInv ratInv_mul_left ratInv_mul_right)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)} {W X Y D S a s m : PTm n}

theorem cancel_right (nz : Γ ⊢[PRAAx] nonzero (determinant W a))
    (eq : Γ ⊢[PRAAx] matEq (matMul X W m a a) (matMul Y W m a a) m a) :
    Γ ⊢[PRAAx] matEq X Y m a := by
  have undo (Z : PTm n) :
      Γ ⊢[PRAAx] matEq (matMul (matMul Z W m a a) (ratInv W a) m a a) Z m a :=
    matEq_trans (matMul_assoc Z W _ m a a a)
      (matEq_trans (matMul_congr_right Z m a a (ratInv_mul_right W a nz)) (matMul_id_right Z m a))
  exact matEq_trans (matEq_symm (undo X))
    (matEq_trans (matMul_congr_left _ m a a eq) (undo Y))

theorem undo_right (T m : PTm n) (nz : Γ ⊢[PRAAx] nonzero (determinant D s)) :
    Γ ⊢[PRAAx] matEq (matMul (matMul T (ratInv D s) m s s) D m s s) T m s :=
  matEq_trans (matMul_assoc T _ D m s s s)
    (matEq_trans (matMul_congr_right T m s s (ratInv_mul_left D s nz)) (matMul_id_right T m s))

theorem constraint_twist (T m : PTm n) (nz : Γ ⊢[PRAAx] nonzero (determinant D s))
    (sw : Γ ⊢[PRAAx] matEq (matMul S W s a a) (matMul D S s s a) s a) :
    Γ ⊢[PRAAx] matEq (matMul (matMul (matMul T (ratInv D s) m s s) S m s a) W m a a)
      (matMul T S m s a) m a := by
  let L := matMul T (ratInv D s) m s s
  exact matEq_trans (matMul_assoc L S W m s a a)
    (matEq_trans (matMul_congr_right L m s a sw)
      (matEq_trans (matEq_symm (matMul_assoc L D S m s s a))
        (matMul_congr_left S m s a (undo_right T m nz))))

#print axioms cancel_right
#print axioms constraint_twist

end LeanProofs.IPRA.Analysis.RationalKernelProduct
