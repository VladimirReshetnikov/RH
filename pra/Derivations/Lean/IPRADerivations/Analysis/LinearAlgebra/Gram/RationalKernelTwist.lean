import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalKernelDifference
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalKernelCancel

/-! # Transporting a pairing difference through an invertible right action

Multiply the new identity on the right by W. Commutation restores the
main term and the action of W on the constraint rows restores the
second correction. Right cancellation then removes W. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants

open_ipra
open GaussianRationalRowIndependence (transpose)
open RationalBlockTriangular (matAdd_congr_matEq)
open RationalKernelProduct (cancel_right undo_right constraint_twist)
open RationalLocalExceptional (matMul_add_left)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matMul_sub_left matSub_congr_matEq)
open RationalPositiveDefiniteInverse (ratInv)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {G H G' H' U V P Q J J' K R S L T W D a b r s : PTm n}

theorem kernel_twist
    (eq : Γ ⊢[PRAAx] differenceIdentity G H U V P Q J K R S L T a b r s)
    (j : Γ ⊢[PRAAx] matEq J (matMul J' W a a a) a a)
    (diff : Γ ⊢[PRAAx] matEq (pairingDifference G H U V P Q b a)
      (matMul (pairingDifference G' H' U V P Q b a) W a a a) a a)
    (comm : Γ ⊢[PRAAx] matEq (matMul W K a a a) (matMul K W a a a) a a)
    (sw : Γ ⊢[PRAAx] matEq (matMul S W s a a) (matMul D S s s a) s a)
    (nw : Γ ⊢[PRAAx] nonzero (determinant W a))
    (nd : Γ ⊢[PRAAx] nonzero (determinant D s)) :
    Γ ⊢[PRAAx] differenceIdentity G' H' U V P Q J' K R S
      (matMul L (ratInv W a) r a a) (matMul T (ratInv D s) a s s) a b r s := by
  have jk := matEq_trans (matMul_congr_left K a a a j)
    (matEq_trans (matMul_assoc J' W K a a a a)
      (matEq_trans (matMul_congr_right J' a a a comm) (matEq_symm (matMul_assoc J' K W a a a a))))
  have left := matEq_trans (matMul_assoc (transpose R r a) (matMul L (ratInv W a) r a a) W a r a a)
    (matMul_congr_right _ a r a (undo_right L r nw))
  refine cancel_right nw (matEq_trans (matEq_symm diff) (matEq_trans eq (matEq_symm ?_)))
  refine matEq_trans (matMul_add_left _ _ W a a a) (matAdd_congr_matEq ?_ ?_)
  · exact matEq_trans (matMul_sub_left _ _ W a a a)
      (matEq_symm (matSub_congr_matEq j jk))
  exact matEq_trans (matMul_add_left _ _ W a a a)
    (matAdd_congr_matEq left (constraint_twist T a nd sw))

#print axioms kernel_twist

end LeanProofs.IPRA.Analysis.PairedDiscriminants
