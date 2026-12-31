import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalKernelCancel
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockAlgebraLiftExchange
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalDoubleCoset

/-! # Transport of rational matrices between local frames -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalDoubleCoset

open_ipra
open RationalMatrixAlgebra
open RationalPositiveDefiniteInverse (ratInv ratInv_mul_left ratInv_mul_right)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def transport (g G γ m : PTm n) := matMul (frame g γ m) G m m m

ipra_subst transport [subst_frame,subst_matMul]

theorem transport_sandwich {g G m : PTm n} (γ : PTm n)
    (hg : Γ ⊢[PRAAx] nonzero (determinant g m)) (hG : Γ ⊢[PRAAx] nonzero (determinant G m)) :
    Γ ⊢[PRAAx] matEq (matMul (matMul g (transport g G γ m) m m m) (ratInv G m) m m m) γ m m := by
  unfold transport frame
  ipra_mat_mul [ratInv_mul_right g m hg,ratInv_mul_right G m hG]

theorem transport_factor {g G γ k m : PTm n}
    (hg : Γ ⊢[PRAAx] nonzero (determinant g m))
    (he : Γ ⊢[PRAAx] matEq g (matMul (matMul γ G m m m) k m m m) m m) :
    Γ ⊢[PRAAx] matEq (matMul (transport g G γ m) k m m m) (identityMat m) m m := by
  unfold transport frame
  ipra_mat_mul [matEq_symm he,ratInv_mul_left g m hg]

theorem transport_mul {g G g' m : PTm n} (γ δ : PTm n)
    (hG : Γ ⊢[PRAAx] nonzero (determinant G m)) :
    Γ ⊢[PRAAx] matEq (matMul (transport g G γ m) (transport G g' δ m) m m m)
      (transport g g' (matMul γ δ m m m) m) m m := by
  unfold transport frame
  ipra_mat_mul [ratInv_mul_right G m hG]

theorem transport_quotient {G Z m : PTm n} (g Y : PTm n)
    (hG : Γ ⊢[PRAAx] nonzero (determinant G m)) (hZ : Γ ⊢[PRAAx] nonzero (determinant Z m)) :
    Γ ⊢[PRAAx] matEq (transport g G (quotient Y Z m) m)
      (quotient (frame g Y m) (frame G Z m) m) m m := by
  have nz := frame_nonzero G Z m hG hZ
  refine RationalKernelProduct.cancel_right nz
    (matEq_trans ?_ (matEq_symm (quotient_mul (frame g Y m) (frame G Z m) m nz)))
  unfold transport quotient frame
  ipra_mat_mul [ratInv_mul_right G m hG,ratInv_mul_left Z m hZ]

theorem transport_identity (γ m : PTm n) :
    Γ ⊢[PRAAx] matEq (transport (identityMat m) (identityMat m) γ m) γ m m := by
  unfold transport frame
  ipra_mat_mul [RationalBlockAlgebraLiftExchange.ratInv_identityMat m]

#print axioms subst_transport
#print axioms transport_sandwich
#print axioms transport_factor
#print axioms transport_mul
#print axioms transport_quotient
#print axioms transport_identity

end LeanProofs.IPRA.Analysis.RationalDoubleCoset
