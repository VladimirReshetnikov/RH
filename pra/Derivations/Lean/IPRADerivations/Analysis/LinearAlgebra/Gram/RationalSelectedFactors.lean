import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalMeetRows
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCoordinateInverse

/-! # Retaining a determinant factor through integral column changes -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalExceptionalImage

open_ipra
open PairedDiscriminants (magnitude)
open RationalDeterminantPrimeIntegral (integerMatrix)
open RationalIntegralBlocks (integerRect integer_mul)
open RationalIntegralSplitting (integral_square)
open RationalMatrixAlgebra
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {A B C R N S T e q d b : PTm n}

theorem full_lower_rect {V : PTm n} (h : Γ ⊢[PRAAx] certificate A R e q)
    (size : Γ ⊢[PRAAx] e ≐ q) (ib : Γ ⊢[PRAAx] integerMatrix B e)
    (iv : Γ ⊢[PRAAx] integerRect V e q)
    (eq : Γ ⊢[PRAAx] matEq R (matMul B V e e q) e q) :
    Γ ⊢[PRAAx] le (magnitude (determinant B e)) (magnitude (determinant (minor A R e q) q)) := by
  ipra_rw [← size] at eq using [subst_matEq,subst_matMul]
  exact full_lower_at h size size.eqSymm ib (integral_square iv size.eqSymm) eq

theorem product_lower
    (h : Γ ⊢[PRAAx] certificate A (matMul (matMul (matMul R N e d b) S e b b) T e b q) e q)
    (size : Γ ⊢[PRAAx] e ≐ q) (ib : Γ ⊢[PRAAx] integerMatrix B e)
    (ic : Γ ⊢[PRAAx] integerRect C e d)
    (eq : Γ ⊢[PRAAx] matEq R (matMul B C e e d) e d)
    (hn : Γ ⊢[PRAAx] integerRect N d b) (hs : Γ ⊢[PRAAx] integerMatrix S b)
    (ht : Γ ⊢[PRAAx] integerRect T b q) :
    Γ ⊢[PRAAx] le (magnitude (determinant B e))
      (magnitude (determinant (minor A (matMul (matMul (matMul R N e d b) S e b b) T e b q) e q) q)) := by
  have first := matEq_trans (matMul_congr_left N e d b eq) (matMul_assoc B C N e e d b)
  have second := matEq_trans (matMul_congr_left S e b b first) (matMul_assoc B _ S e e b b)
  exact full_lower_rect h size ib (integer_mul (integer_mul (integer_mul ic hn) hs) ht)
    (matEq_trans (matMul_congr_left T e b q second) (matMul_assoc B _ T e e b q))

#print axioms full_lower_rect
#print axioms product_lower

end LeanProofs.IPRA.Analysis.RationalExceptionalImage
