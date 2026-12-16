import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameTransitionFactor

/-! # Reversing a transition preserves its fixed columns -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalSplitColumn

open_ipra
open RationalMatrixAlgebra
open RationalPositiveDefiniteInverse (ratInv ratInv_mul_left)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)} {U V X Y q Z t : PTm n}

theorem transition_inverse (x : Γ ⊢[PRAAx] nonzero (determinant X q))
    (y : Γ ⊢[PRAAx] nonzero (determinant Y q)) :
    Γ ⊢[PRAAx] matEq (matMul (transition X Y q) (transition Y X q) q q q) (identityMat q) q q :=
  matEq_trans (matMul_assoc (ratInv X q) Y _ q q q q)
    (matEq_trans (matMul_congr_right _ q q q (transition_right X y)) (ratInv_mul_left X q x))

theorem right_inverse (u : Γ ⊢[PRAAx] nonzero (determinant U q))
    (v : Γ ⊢[PRAAx] nonzero (determinant V q))
    (x : Γ ⊢[PRAAx] nonzero (determinant X q))
    (y : Γ ⊢[PRAAx] nonzero (determinant Y q)) :
    Γ ⊢[PRAAx] matEq (matMul (rightFactor U V X Y q) (rightFactor V U Y X q) q q q)
      (identityMat q) q q :=
  transition_inverse (product_nonsingular u x) (product_nonsingular v y)

theorem right_reverse_fixed (u : Γ ⊢[PRAAx] nonzero (determinant U q))
    (v : Γ ⊢[PRAAx] nonzero (determinant V q))
    (x : Γ ⊢[PRAAx] nonzero (determinant X q))
    (y : Γ ⊢[PRAAx] nonzero (determinant Y q))
    (e : Γ ⊢[PRAAx] matEq (matMul (rightFactor U V X Y q) Z q q t) Z q t) :
    Γ ⊢[PRAAx] matEq (matMul (rightFactor V U Y X q) Z q q t) Z q t :=
  matEq_trans (matMul_congr_right _ q q t (matEq_symm e))
    (matEq_trans (matEq_symm (matMul_assoc _ _ Z q q q t))
      (matEq_trans (matMul_congr_left Z q q t (right_inverse v u y x)) (matMul_id_left Z q t)))

#print axioms right_inverse
#print axioms right_reverse_fixed

end LeanProofs.IPRA.Analysis.RationalSplitColumn
