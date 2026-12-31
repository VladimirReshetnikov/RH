import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalRegularTransition

/-! # Products and inverses of regular block isometries

The inverse preserves the form by pulling back along a right inverse.
This argument uses invertibility of the change of frame alone and
works even for a degenerate form. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalDoubleCoset

open_ipra
open RationalBlockAlgebraDeterminant (isBlockAlgMat_matMul isBlockAlgMat_ratInv)
open RationalGramPullback (metricGram_mul metricGram_right_inverse)
open RationalMatrixAlgebra
open RationalNonzero (nonzero_of_rationalEq)
open RationalPositiveDefiniteInverse (ratInv ratInv_mul_right ratInv_nonzero_det)
open RationalPrimeValuation (nonzero_multiply)
open RationalStarAlgebraTraceForm (isRatAlg isCommRatAlg)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E a H U h A B : PTm n}

theorem regular_mul (alg : Γ ⊢[PRAAx] isRatAlg E a h)
    (l : Γ ⊢[PRAAx] regularGL E a U h A) (r : Γ ⊢[PRAAx] regularGL E a U h B) :
    Γ ⊢[PRAAx] regularGL E a U h (matMul A B (U*h) (U*h) (U*h)) :=
  .andI (isBlockAlgMat_matMul alg l.andE₁ r.andE₁)
    (nonzero_of_rationalEq (nonzero_multiply l.andE₂ r.andE₂) (determinant_matMul _ _ _))

theorem regular_inv (alg : Γ ⊢[PRAAx] isCommRatAlg E a h)
    (l : Γ ⊢[PRAAx] regularGL E a U h A) :
    Γ ⊢[PRAAx] regularGL E a U h (ratInv A (U*h)) :=
  .andI (isBlockAlgMat_ratInv alg l.andE₁ l.andE₂) (ratInv_nonzero_det _ _ l.andE₂)

theorem isometry_mul (alg : Γ ⊢[PRAAx] isRatAlg E a h)
    (l : Γ ⊢[PRAAx] isometry E a H U h A) (r : Γ ⊢[PRAAx] isometry E a H U h B) :
    Γ ⊢[PRAAx] isometry E a H U h (matMul A B (U*h) (U*h) (U*h)) :=
  .andI (regular_mul alg l.andE₁ r.andE₁)
    (matEq_trans (metricGram_mul B (U*h) l.andE₂) r.andE₂)

theorem isometry_inv (alg : Γ ⊢[PRAAx] isCommRatAlg E a h)
    (l : Γ ⊢[PRAAx] isometry E a H U h A) :
    Γ ⊢[PRAAx] isometry E a H U h (ratInv A (U*h)) :=
  .andI (regular_inv alg l.andE₁)
    (metricGram_right_inverse (ratInv_mul_right _ _ l.andE₁.andE₂) l.andE₂)

#print axioms regular_mul
#print axioms regular_inv
#print axioms isometry_mul
#print axioms isometry_inv

end LeanProofs.IPRA.Analysis.RationalDoubleCoset
