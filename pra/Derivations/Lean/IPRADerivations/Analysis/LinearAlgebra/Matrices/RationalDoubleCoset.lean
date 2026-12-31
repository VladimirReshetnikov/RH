import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPositiveDefiniteInverse
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixProducts
import IPRADerivations.Core.Chain

/-! # Double coset factorization from two frames

For A = g⁻¹Y and A' = g'⁻¹Y', the left factor Y Y'⁻¹
matches the two frames. The remaining right factor is A' A⁻¹. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalDoubleCoset

open_ipra
open RationalMatrixAlgebra
open RationalNonzero (nonzero_of_rationalEq)
open RationalPositiveDefiniteInverse
  (ratInv subst_ratInv ratInv_mul_left ratInv_mul_right ratInv_nonzero_det)
open RationalPrimeValuation (nonzero nonzero_multiply)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def frame (g Y m : PTm n) := matMul (ratInv g m) Y m m m
def quotient (X Y m : PTm n) := matMul X (ratInv Y m) m m m

ipra_subst frame [subst_matMul,subst_ratInv]
ipra_subst quotient [subst_matMul,subst_ratInv]

theorem mul_frame (g Y m : PTm n) (hg : Γ ⊢[PRAAx] nonzero (determinant g m)) :
    Γ ⊢[PRAAx] matEq (matMul g (frame g Y m) m m m) Y m m :=
  matMul_inverse_pair_left Y m (ratInv_mul_right g m hg)

theorem quotient_mul (X Y m : PTm n) (hY : Γ ⊢[PRAAx] nonzero (determinant Y m)) :
    Γ ⊢[PRAAx] matEq (matMul (quotient X Y m) Y m m m) X m m :=
  matMul_inverse_pair_right X m (ratInv_mul_left Y m hY)

theorem frame_nonzero (g Y m : PTm n) (hg : Γ ⊢[PRAAx] nonzero (determinant g m))
    (hY : Γ ⊢[PRAAx] nonzero (determinant Y m)) :
    Γ ⊢[PRAAx] nonzero (determinant (frame g Y m) m) :=
  nonzero_of_rationalEq (nonzero_multiply (ratInv_nonzero_det g m hg) hY)
    (determinant_matMul _ _ _)

theorem quotient_nonzero (X Y m : PTm n) (hX : Γ ⊢[PRAAx] nonzero (determinant X m))
    (hY : Γ ⊢[PRAAx] nonzero (determinant Y m)) :
    Γ ⊢[PRAAx] nonzero (determinant (quotient X Y m) m) :=
  nonzero_of_rationalEq (nonzero_multiply hX (ratInv_nonzero_det Y m hY))
    (determinant_matMul _ _ _)

theorem factor (g g' Y Y' m : PTm n)
    (hg : Γ ⊢[PRAAx] nonzero (determinant g m)) (hg' : Γ ⊢[PRAAx] nonzero (determinant g' m))
    (hY : Γ ⊢[PRAAx] nonzero (determinant Y m)) (hY' : Γ ⊢[PRAAx] nonzero (determinant Y' m)) :
    let γ := quotient Y Y' m
    let k := quotient (frame g' Y' m) (frame g Y m) m
    Γ ⊢[PRAAx] matEq g (matMul (matMul γ g' m m m) k m m m) m m := by
  intro γ k
  let A := frame g Y m
  have matchFrame := matEq_trans (matMul_replace_right γ m (mul_frame g' Y' m hg'))
    (quotient_mul Y Y' m hY')
  have inv := ratInv_mul_right A m (frame_nonzero g Y m hg hY)
  exact ipra_chain matEq_trans [
    matEq_symm (matMul_inverse_pair_right g m inv),
    matMul_congr_left (ratInv A m) m m m (matEq_trans (mul_frame g Y m hg) (matEq_symm matchFrame)),
    matMul_assoc (matMul γ g' m m m) (frame g' Y' m) (ratInv A m) m m m m]

#print axioms subst_frame
#print axioms subst_quotient
#print axioms mul_frame
#print axioms quotient_mul
#print axioms frame_nonzero
#print axioms quotient_nonzero
#print axioms factor

end LeanProofs.IPRA.Analysis.RationalDoubleCoset
